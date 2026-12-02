// checkrtl rule `depth`: long combinational paths.
//
// The number of logic levels between two registers decides how fast the
// design can be clocked.  Before synthesis there are no gates to count, but
// the RTL operators are there, and a path that goes through sixty of them
// will not become a short one.  The rule measures, for every register and
// every output of a top module, the longest path that ends there, in LEVELS:
//
//   * one level per operator cell (`$add`, `$mux`, `$eq` ...), whatever its
//     width: a 64-bit adder counts like a 2-bit one;
//   * a chain of the same associative operator (`a | b | c | d ...`, what a
//     `case` item with many labels becomes) counts as the balanced tree any
//     synthesis tool makes of it: log2 of its number of operands;
//   * one level per assignment under a condition in an always block, and one
//     more for every level of nesting of that condition;
//   * nothing for a plain copy.
//
// It is a design-level measure: a path is followed through module ports, up
// and down the hierarchy, from the register (or top-level input) that
// launches it to the register (or top-level output) that captures it.  Each
// module is first summarised (the longest path from inside it to each
// output, and from each input port to each output); the instances are then
// walked from the top, each receiving the levels already accumulated on its
// inputs, and where those paths start.
//
// A latch output starts a path, like a register.  A path through a
// combinational loop has no length: the loop is cut (`combloop` reports it).
//
// Reported: the paths longer than `-max-depth <n>` levels (default 40), with
// where the path starts in the design.  The registers of one instance that
// capture paths from the same start are one finding, on the deepest of them.

#include "../clock_elab.h"

YOSYS_NAMESPACE_BEGIN
namespace checkrtl {

namespace {

using Elab = DesignCdc::Elab;
const int kNone = -1000000000;

// What does not change from one instance of a module to the next.
struct ModuleDepth {
	std::vector<int> input_bit;                                               // net -> an input port bit on it, or -1
	std::unordered_map<CombNode, std::vector<std::pair<uint32_t, BitId>>> child_out; // net -> (instance, child output bit)
	// Per output port bit: the longest path that starts inside the module,
	// and the longest one that starts on an input port.
	std::unordered_map<BitId, int> internal, through;
	// The same, from each input port apart (when `per_input`): the longest
	// path from one input says nothing about the others.
	bool per_input = false;
	std::unordered_map<BitId, std::unordered_map<const RTLIL::Wire *, int>> through_from;
	// The output nets of a tree of one associative operator: the operands
	// of the whole tree, and the depth of the balanced tree.
	struct Tree {
		std::vector<CombNode> leaves;
		int weight = 1;
	};
	std::unordered_map<CombNode, Tree> trees;
	// Where the `internal` path of an output bit starts, by name inside the
	// module (an index into `origins`).
	std::unordered_map<BitId, uint32_t> internal_origin;
	std::vector<std::string> origins;
};

// Budget of the per-input summaries: input ports x graph nodes of a module.
const size_t kPerInputBudget = 40u * 1000 * 1000;

std::string depth_name_of(const ModuleGraph &g, CombNode n);

struct DepthAnalysis {
	Elab &e;
	std::unordered_map<const ModuleSeq *, std::unique_ptr<ModuleDepth>> modules;

	explicit DepthAnalysis(Elab &e) : e(e) {}

	enum Mode {
		Internal, // paths that start inside the module
		Through,  // paths that start on an input port
		Instance, // both, with what arrives on the input ports
	};

	struct Result {
		std::vector<int> depth;
		std::vector<CombNode> pred; // where the longest path comes from; none at its start
		// The nets where the longest path comes out of a child instance it
		// starts in: (index of the instance, output bit of the child).
		std::unordered_map<CombNode, std::pair<uint32_t, BitId>> child_start;
	};

	// The name, inside the module, of where a path starts.
	std::string local_origin(const ModuleSeq *seq, const Result &r, CombNode start)
	{
		if (!seq->comb().is_net(start))
			return "a constant";
		auto from_child = r.child_start.find(start);
		if (from_child != r.child_start.end()) {
			const ModuleSeq::Inst &inst = seq->insts()[from_child->second.first];
			const ModuleDepth &child = *modules.at(inst.child);
			auto origin = child.internal_origin.find(from_child->second.second);
			if (origin != child.internal_origin.end())
				return inst.cell->name.unescape() + "." + child.origins[origin->second];
		}
		return depth_name_of(seq->graph(), start);
	}

	const ModuleDepth &module_depth(const ModuleSeq *seq)
	{
		auto it = modules.find(seq);
		if (it != modules.end())
			return *it->second;
		auto owned = std::make_unique<ModuleDepth>();
		ModuleDepth &m = *owned;
		const ModuleGraph &g = seq->graph();
		m.input_bit.assign(g.num_nets(), -1);
		for (auto wire : g.wires())
			if (wire->port_input)
				for (int k = 0; k < wire->width; k++)
					m.input_bit[g.net(g.wire_base(wire) + k)] = int(g.wire_base(wire) + k);
		for (uint32_t i = 0; i < seq->insts().size(); i++) {
			const ModuleSeq::Inst &inst = seq->insts()[i];
			if (inst.child == nullptr)
				continue;
			module_depth(inst.child); // children first
			const ModuleGraph &cgraph = inst.child->graph();
			for (auto &conn : inst.cell->connections()) {
				RTLIL::Wire *port = cgraph.module()->wire(conn.first);
				if (port == nullptr || !port->port_output)
					continue;
				for (int k = 0; k < conn.second.size() && k < port->width; k++)
					if (seq->net_of(conn.second[k]) != Elab::none)
						m.child_out[seq->net_of(conn.second[k])].push_back({i, cgraph.wire_base(port) + k});
			}
		}
		find_trees(seq, m);
		modules[seq] = std::move(owned);
		std::unordered_map<BitId, int> no_arrival;
		std::unordered_map<std::string, uint32_t> origin_ids;
		for (int mode : {Internal, Through}) {
			Result r = compute(seq, Mode(mode), no_arrival);
			for (auto wire : g.wires())
				if (wire->port_output)
					for (int k = 0; k < wire->width; k++) {
						BitId bit = g.wire_base(wire) + k;
						int depth = r.depth[g.net(bit)];
						if (depth > kNone / 2)
							(mode == Internal ? m.internal : m.through)[bit] = depth;
						if (depth >= 0 && mode == Internal) {
							CombNode start = CombNode(g.net(bit));
							for (int steps = 0; steps < 1000000 && r.pred[start] != Elab::none; steps++)
								start = r.pred[start];
							std::string origin = local_origin(seq, r, start);
							auto id = origin_ids.find(origin);
							if (id == origin_ids.end()) {
								id = origin_ids.emplace(origin, uint32_t(m.origins.size())).first;
								m.origins.push_back(origin);
							}
							m.internal_origin[bit] = id->second;
						}
					}
		}
		std::vector<const RTLIL::Wire *> inputs;
		for (auto wire : g.wires())
			if (wire->port_input)
				inputs.push_back(wire);
		if (inputs.size() > 1 && !m.through.empty() && inputs.size() * seq->comb().num_nodes() <= kPerInputBudget) {
			m.per_input = true;
			for (auto input : inputs) {
				Result r = compute(seq, Through, no_arrival, input);
				for (auto &out : m.through) {
					int depth = r.depth[g.net(out.first)];
					if (depth > kNone / 2)
						m.through_from[out.first][input] = depth;
				}
			}
		}
		return m;
	}

	// Chains of one associative operator, read as balanced trees.
	void find_trees(const ModuleSeq *seq, ModuleDepth &m)
	{
		const ModuleGraph &g = seq->graph();
		auto associative = [](RTLIL::Cell *cell) {
			return cell->type.in(ID($or), ID($and), ID($xor), ID($logic_or), ID($logic_and));
		};
		// A cell whose output only feeds one other cell of its type is
		// inside a tree; `inner` maps its output nets to (cell, bit).
		std::unordered_map<RTLIL::Cell *, RTLIL::Cell *> parent;
		std::unordered_map<NetId, std::pair<RTLIL::Cell *, int>> inner;
		for (auto cell : g.module()->cells()) {
			if (!associative(cell))
				continue;
			RTLIL::Cell *reader = nullptr;
			bool ok = true;
			const RTLIL::SigSpec &y = cell->getPort(ID::Y);
			for (auto &bit : y) {
				if (bit.wire == nullptr) {
					ok = false;
					break;
				}
				for (BitId name : g.net_bits(g.net(g.bit_id(bit))))
					for (auto &pin : g.readers(name)) {
						const Node &node = g.node(pin.node);
						if (node.kind != NodeKind::Cell || pin.role != PinRole::CellInput || node.cell->type != cell->type ||
						    (reader != nullptr && reader != node.cell))
							ok = false;
						else
							reader = node.cell;
					}
			}
			if (!ok || reader == nullptr || reader == cell)
				continue;
			parent[cell] = reader;
			for (int k = 0; k < y.size(); k++)
				inner[g.net(g.bit_id(y[k]))] = {cell, k};
		}
		if (parent.empty())
			return;
		for (auto root : g.module()->cells()) {
			if (!associative(root) || parent.count(root))
				continue;
			bool bitwise = root->type.in(ID($or), ID($and), ID($xor));
			const RTLIL::SigSpec &y = root->getPort(ID::Y);
			for (int k = 0; k < y.size(); k++) {
				if (y[k].wire == nullptr)
					continue;
				ModuleDepth::Tree tree;
				int cells = 0;
				std::vector<std::pair<RTLIL::Cell *, int>> todo = {{root, k}};
				while (!todo.empty()) {
					auto [cell, offset] = todo.back();
					todo.pop_back();
					cells++;
					for (auto port : {ID::A, ID::B}) {
						const RTLIL::SigSpec &sig = cell->getPort(port);
						for (int b = 0; b < sig.size(); b++) {
							if ((bitwise && b != offset) || sig[b].wire == nullptr)
								continue;
							NetId net = g.net(g.bit_id(sig[b]));
							auto in = inner.find(net);
							if (in != inner.end() && parent[in->second.first] == cell)
								todo.push_back(in->second);
							else
								tree.leaves.push_back(CombNode(net));
						}
					}
				}
				if (cells < 3)
					continue; // two cells are two levels either way
				while ((1 << tree.weight) < cells + 1)
					tree.weight++;
				m.trees[CombNode(g.net(g.bit_id(y[k])))] = std::move(tree);
			}
		}
	}

	// The longest path to every node of one module.
	// `only`: in mode Through, the one input port the paths start on.
	Result compute(const ModuleSeq *seq, Mode mode, const std::unordered_map<BitId, int> &arrival,
		       const RTLIL::Wire *only = nullptr)
	{
		const ModuleGraph &g = seq->graph();
		const ModuleDepth &m = *modules.at(seq);
		const CombGraph &cg = seq->comb();
		size_t n_nodes = cg.num_nodes();
		Result r;
		r.depth.assign(n_nodes, kNone);
		r.pred.assign(n_nodes, Elab::none);
		std::vector<uint8_t> state(n_nodes, 0); // 0 new, 1 open, 2 done
		// The arcs into a node from child instances, with their weight.
		struct In {
			CombNode from;
			int weight;
		};
		std::vector<In> ins;
		auto start_value = [&](CombNode n, bool &is_start) {
			is_start = true;
			if (!cg.is_net(n)) {
				is_start = false;
				return kNone;
			}
			if (seq->regs_driving(n) != nullptr || cg.is_latch(n))
				return mode == Through ? kNone : 0;
			if (m.input_bit[n] >= 0) {
				if (mode == Internal)
					return kNone;
				if (mode == Through)
					return only == nullptr || g.sigbit(BitId(m.input_bit[n])).wire == only ? 0 : kNone;
				auto it = arrival.find(BitId(m.input_bit[n]));
				return it == arrival.end() ? 0 : it->second;
			}
			is_start = false;
			return kNone;
		};
		auto collect = [&](CombNode n) {
			ins.clear();
			if (cg.loop_of(n) != 0)
				return;
			bool net = cg.is_net(n);
			auto tree = m.trees.find(n);
			if (tree != m.trees.end()) {
				for (CombNode leaf : tree->second.leaves)
					ins.push_back({leaf, tree->second.weight});
				return;
			}
			for (auto &arc : cg.in(n)) {
				if (arc.latched)
					continue;
				int weight = arc.copy ? 0 : net ? 1 : cg.is_net(arc.to) ? 0 : 1;
				ins.push_back({arc.to, weight});
			}
			auto it = m.child_out.find(n);
			if (it == m.child_out.end())
				return;
			for (auto &out : it->second) {
				const ModuleSeq::Inst &inst = seq->insts()[out.first];
				const ModuleDepth &child = *modules.at(inst.child);
				auto through = child.through.find(out.second);
				if (through == child.through.end())
					continue;
				const ModuleGraph &cgraph = inst.child->graph();
				for (BitId in : inst.child->comb().output_deps(out.second)) {
					RTLIL::SigBit child_in = cgraph.sigbit(in);
					auto conn = inst.cell->connections().find(child_in.wire->name);
					if (conn == inst.cell->connections().end() || child_in.offset >= conn->second.size())
						continue;
					CombNode from = seq->net_of(conn->second[child_in.offset]);
					if (from == Elab::none)
						continue;
					int weight = through->second;
					if (child.per_input) {
						auto per_out = child.through_from.find(out.second);
						if (per_out == child.through_from.end())
							continue;
						auto per_in = per_out->second.find(child_in.wire);
						if (per_in == per_out->second.end())
							continue;
						weight = per_in->second;
					}
					ins.push_back({from, weight});
				}
			}
		};
		std::vector<CombNode> stack;
		for (CombNode root = 0; root < n_nodes; root++) {
			if (state[root] != 0)
				continue;
			stack.push_back(root);
			while (!stack.empty()) {
				CombNode n = stack.back();
				bool is_start = false;
				int value = start_value(n, is_start);
				if (is_start) {
					r.depth[n] = value;
					state[n] = 2;
					stack.pop_back();
					continue;
				}
				collect(n);
				if (state[n] == 0) {
					state[n] = 1;
					bool pushed = false;
					for (auto &in : ins)
						if (state[in.from] == 0) {
							stack.push_back(in.from);
							pushed = true;
						}
					if (pushed)
						continue;
				}
				// Every source is known (an open one is a cycle: cut).
				int best = kNone;
				CombNode pred = Elab::none;
				for (auto &in : ins)
					if (state[in.from] == 2 && r.depth[in.from] > kNone / 2 && r.depth[in.from] + in.weight > best) {
						best = r.depth[in.from] + in.weight;
						pred = in.from;
					}
				// A path that starts inside a child instance.
				if (mode != Through) {
					auto it = m.child_out.find(n);
					if (it != m.child_out.end())
						for (auto &out : it->second) {
							const ModuleDepth &child = *modules.at(seq->insts()[out.first].child);
							auto internal = child.internal.find(out.second);
							if (internal != child.internal.end() && internal->second > best) {
								best = internal->second;
								pred = Elab::none;
								r.child_start[n] = out;
							}
						}
					// A net nothing drives, or a constant: a path can start here.
					if (best < 0 && cg.is_net(n) && cg.in(n).empty() && m.child_out.find(n) == m.child_out.end())
						best = 0;
				}
				if (pred != Elab::none)
					r.child_start.erase(n);
				r.depth[n] = best;
				r.pred[n] = pred;
				state[n] = 2;
				stack.pop_back();
			}
		}
		return r;
	}
};

std::string depth_name_of(const ModuleGraph &g, CombNode n)
{
	RTLIL::SigBit best;
	for (BitId bit : g.net_bits(NetId(n))) {
		RTLIL::SigBit sig = g.sigbit(bit);
		if (best.wire == nullptr || (sig.wire->name.isPublic() && !best.wire->name.isPublic()))
			best = sig;
	}
	return Elab::bit_name(best);
}

} // namespace

void depth_run(Elab &e, int max_depth)
{
	DepthAnalysis analysis(e);
	// What arrives on the input ports of every instance: the levels, and
	// where in the design that path starts (an index into `origins`).
	std::vector<std::unordered_map<BitId, int>> arrival(e.ctx.size());
	std::vector<std::unordered_map<BitId, uint32_t>> arrival_origin(e.ctx.size());
	std::vector<std::string> origins;
	std::unordered_map<std::string, uint32_t> origin_ids;
	for (uint32_t ci = 0; ci < e.ctx.size(); ci++) {
		const ModuleSeq *seq = e.dc.instances_[ci].seq;
		const ModuleGraph &g = seq->graph();
		const CombGraph &cg = seq->comb();
		const ModuleDepth &m = analysis.module_depth(seq);
		DepthAnalysis::Result r = analysis.compute(seq, DepthAnalysis::Instance, arrival[ci]);

		// Where the longest path to a node starts in this instance.
		std::vector<CombNode> start_memo(cg.num_nodes(), Elab::none);
		auto start_of = [&](CombNode n) {
			std::vector<CombNode> walked;
			CombNode s = n;
			for (int steps = 0; steps < 1000000 && start_memo[s] == Elab::none && r.pred[s] != Elab::none; steps++) {
				walked.push_back(s);
				s = r.pred[s];
			}
			if (start_memo[s] != Elab::none)
				s = start_memo[s];
			for (CombNode w : walked)
				start_memo[w] = s;
			return s;
		};
		// ... and in the design.
		auto origin_of = [&](CombNode start) -> std::string {
			if (!cg.is_net(start))
				return "a constant";
			if (m.input_bit[start] >= 0) {
				auto it = arrival_origin[ci].find(BitId(m.input_bit[start]));
				if (it != arrival_origin[ci].end())
					return origins[it->second];
			}
			return e.qualified(ci, analysis.local_origin(seq, r, start));
		};

		// What reaches the instances below.
		for (uint32_t i = 0; i < seq->insts().size(); i++) {
			int child = e.ctx[ci].children[i];
			const ModuleSeq::Inst &inst = seq->insts()[i];
			if (child < 0 || inst.child == nullptr)
				continue;
			const ModuleGraph &cgraph = inst.child->graph();
			for (auto &conn : inst.cell->connections()) {
				RTLIL::Wire *port = cgraph.module()->wire(conn.first);
				if (port == nullptr || !port->port_input)
					continue;
				for (int k = 0; k < conn.second.size() && k < port->width; k++) {
					CombNode net = seq->net_of(conn.second[k]);
					if (net == Elab::none || r.depth[net] <= 0)
						continue;
					arrival[child][cgraph.wire_base(port) + k] = r.depth[net];
					std::string origin = origin_of(start_of(net));
					auto id = origin_ids.find(origin);
					if (id == origin_ids.end()) {
						id = origin_ids.emplace(origin, uint32_t(origins.size())).first;
						origins.push_back(origin);
					}
					arrival_origin[child][cgraph.wire_base(port) + k] = id->second;
				}
			}
		}

		// The endpoints: what registers capture, and the outputs of a top
		// module.  Per wire, its worst bit.
		struct Worst {
			int depth = kNone;
			BitId bit = 0;
			CombNode end = Elab::none;
		};
		std::map<RTLIL::Wire *, Worst> worst;
		auto endpoint = [&](BitId bit, CombNode end) {
			if (end == Elab::none || r.depth[end] <= max_depth)
				return;
			Worst &w = worst[g.sigbit(bit).wire];
			if (r.depth[end] > w.depth)
				w = Worst{r.depth[end], bit, end};
		};
		for (auto &reg : seq->regs()) {
			endpoint(reg.q, reg.d);
			for (CombNode control : reg.controls)
				endpoint(reg.q, control);
		}
		if (e.dc.instances_[ci].parent < 0)
			for (auto wire : g.wires())
				if (wire->port_output)
					for (int k = 0; k < wire->width; k++)
						endpoint(g.wire_base(wire) + k, CombNode(g.net(g.wire_base(wire) + k)));

		// One finding per start of path: the endpoints that share it are
		// the same logic cone, seen from each of its registers.
		struct Group {
			Worst worst;
			std::vector<std::pair<int, std::string>> others; // (depth, name)
		};
		std::map<std::pair<bool, std::string>, Group> groups; // (is a register, origin)
		for (auto &it : worst) {
			bool is_reg = !it.first->port_output || seq->regs_driving(CombNode(g.net(it.second.bit))) != nullptr;
			Group &group = groups[{is_reg, origin_of(start_of(it.second.end))}];
			std::string name = it.first->name.unescape();
			if (it.second.depth > group.worst.depth) {
				if (group.worst.end != Elab::none)
					group.others.push_back({group.worst.depth, g.sigbit(group.worst.bit).wire->name.unescape()});
				group.worst = it.second;
			} else {
				group.others.push_back({it.second.depth, name});
			}
		}
		for (auto &it : groups) {
			const Worst &w = it.second.worst;
			bool is_reg = it.first.first;
			// The named nets the path goes through in this instance.
			CombNode start = w.end;
			std::string via;
			int named = 0;
			for (int steps = 0; steps < 100000 && r.pred[start] != Elab::none; steps++) {
				start = r.pred[start];
				if (cg.is_net(start) && named < 3 && r.pred[start] != Elab::none) {
					std::string name = depth_name_of(g, start);
					if (name.find('$') == std::string::npos && via.find(name) == std::string::npos) {
						via = name + (via.empty() ? "" : ", ") + via;
						named++;
					}
				}
			}
			std::string text = stringf("the longest combinational path %s is %d level%s deep (limit %d); it starts at %s",
						   is_reg ? "into this register" : "to this output", w.depth, w.depth == 1 ? "" : "s", max_depth,
						   it.first.second);
			if (cg.is_net(start) && r.depth[start] > 0 && m.input_bit[start] >= 0)
				text += stringf(", enters this instance on %s after %d level%s", depth_name_of(g, start), r.depth[start],
						r.depth[start] == 1 ? "" : "s");
			if (!via.empty())
				text += " and goes through " + via;
			if (!it.second.others.empty()) {
				auto &others = it.second.others;
				std::sort(others.begin(), others.end(), [](auto &a, auto &b) { return a.first != b.first ? a.first > b.first : a.second < b.second; });
				text += stringf("; %d more %s of this instance end%s a path from the same start: ", int(others.size()),
						is_reg ? (others.size() == 1 ? "register" : "registers") : (others.size() == 1 ? "output" : "outputs"),
						others.size() == 1 ? "s" : "");
				for (size_t k = 0; k < others.size() && k < 4; k++)
					text += stringf("%s%s (%d)", k ? ", " : "", others[k].second, others[k].first);
				if (others.size() > 4)
					text += stringf(", +%d more", int(others.size()) - 4);
			}
			e.add_finding("depth", "path", ci, w.bit, text, {"from " + it.first.second});
		}
		arrival[ci].clear();
		arrival_origin[ci].clear();
	}
}

} // namespace checkrtl
YOSYS_NAMESPACE_END
