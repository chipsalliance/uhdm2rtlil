// Function support for UHDM to RTLIL conversion
// This file contains all function-related code including:
// - Function call evaluation (compile-time and runtime)
// - Recursive function support
// - Function output parameters
// - Function inlining and process generation

#include "uhdm2rtlil.h"
#include <uhdm/uhdm.h>
#include <uhdm/function.h>
#include <uhdm/func_call.h>
#include <uhdm/assignment.h>
#include <uhdm/operation.h>
#include <uhdm/constant.h>
#include <uhdm/ref_obj.h>
#include <uhdm/bit_select.h>
#include <uhdm/param_assign.h>
#include <uhdm/continue_stmt.h>
#include <uhdm/break_stmt.h>
#include <uhdm/module_inst.h>
#include <uhdm/var_select.h>
#include <uhdm/array_var.h>
#include <uhdm/array_typespec.h>
#include <uhdm/if_else.h>
#include <uhdm/if_stmt.h>
#include <uhdm/begin.h>
#include <uhdm/named_begin.h>
#include <uhdm/UhdmListener.h>
#include <uhdm/io_decl.h>
#include <uhdm/logic_var.h>
#include <uhdm/integer_var.h>
#include <uhdm/ref_typespec.h>
#include <uhdm/logic_typespec.h>
#include <uhdm/variables.h>
#include <uhdm/integer_typespec.h>
#include <uhdm/int_typespec.h>
#include <uhdm/short_int_typespec.h>
#include <uhdm/long_int_typespec.h>
#include <uhdm/byte_typespec.h>
#include <uhdm/bit_typespec.h>
#include <uhdm/case_stmt.h>
#include <uhdm/case_item.h>
#include <uhdm/for_stmt.h>
#include <uhdm/while_stmt.h>
#include <uhdm/repeat.h>
#include <uhdm/return_stmt.h>
#include <uhdm/method_func_call.h>
#include <uhdm/method_task_call.h>
#include <uhdm/class_var.h>
#include <uhdm/uhdm_vpi_user.h>
#include <functional>
#include <uhdm/enum_const.h>
#include <uhdm/range.h>
#include <uhdm/parameter.h>

YOSYS_NAMESPACE_BEGIN

// Evaluate function call at compile time (for initial blocks)
// Whether a numeric_std formal's type is SIGNED -- in VHDL-2008 that is
// UNRESOLVED_SIGNED (SIGNED is its resolved subtype), the name Surelog binds
// the formal to; `with_integer` also counts INTEGER (to_unsigned's ARG).
static bool numeric_std_signed_ts(const UHDM::typespec* ts, bool with_integer) {
    std::string tn(ts->VpiName());
    for (auto& ch : tn) ch = (char)std::tolower((unsigned char)ch);
    if (tn == "signed" || tn == "unresolved_signed") return true;
    if (with_integer && tn == "integer") return true;
    if (auto lt = dynamic_cast<const UHDM::logic_typespec*>(ts)) return lt->VpiSigned();
    return false;
}

// `(others => x)`, nested to any depth (`(others => (others => '0'))`),
// with x a one-bit constant: the bit every element holds.
static bool vhdl_others_fill(const UHDM::any* e, RTLIL::State& bit) {
    for (int depth = 0; e && depth < 8; depth++) {
        if (auto c = dynamic_cast<const UHDM::constant*>(e)) {
            std::string v(c->VpiValue());
            if (c->VpiSize() != 1 || v.size() < 5 || v.compare(0, 4, "BIN:") != 0) return false;
            char b = v.back();
            if (b != '0' && b != '1') return false;
            bit = b == '1' ? RTLIL::State::S1 : RTLIL::State::S0;
            return true;
        }
        auto op = dynamic_cast<const UHDM::operation*>(e);
        if (!op || op->VpiOpType() != vpiAssignmentPatternOp || !op->Operands() ||
            op->Operands()->size() != 1)
            return false;
        auto tp = dynamic_cast<const UHDM::tagged_pattern*>((*op->Operands())[0]);
        if (!tp || !tp->Typespec() || tp->Typespec()->VpiName() != "default") return false;
        e = tp->Pattern();
    }
    return false;
}

// A whole VHDL string FORMAL read as a value.  The evaluator seeds such a
// formal in index layout, its first character at the LSB, so that `p(i)`
// indexes it (#2278); a value copied out of it whole -- into a local, a
// record field or a `return` -- is laid out like a literal, the first
// character at the MSB.  Without this `mc.prefix := prefix` and `return
// prefix` folded the string reversed (nvc issue852).
static bool vhdl_whole_string_formal(const UHDM::any* e) {
    auto r = dynamic_cast<const UHDM::ref_obj*>(e);
    if (!r || r->UhdmType() != UHDM::uhdmref_obj) return false;
    auto io = dynamic_cast<const UHDM::io_decl*>(r->Actual_group());
    if (!io || !io->Typespec()) return false;
    auto st = dynamic_cast<const UHDM::string_typespec*>(io->Typespec()->Actual_typespec());
    return st && (!st->Ranges() || st->Ranges()->empty());
}

static RTLIL::Const reverse_chars8(const RTLIL::Const& v) {
    if (v.size() < 16 || v.size() % 8 != 0) return v;
    int n = v.size() / 8;
    RTLIL::Const rev = v;
    for (int k = 0; k < n; k++)
        for (int b = 0; b < 8; b++)
            rev.set(k * 8 + b, v[(n - 1 - k) * 8 + b]);
    return rev;
}

// A two-index select `r(k)(m)` of a VHDL ARRAY-OF-ARRAYS local of
// multi-bit elements (`variable r : arr2_t(0 to 99)(0 to 3)`, arr2_t an array
// of integer arrays): the evaluator's array locals take the second index as a
// BIT of the row, so such a fold computed garbage (nvc issue1274's init, a
// constant whose rows then initialise signals).  Not modelled yet (#2320).
static bool vhdl_local_array_of_arrays_2idx(const UHDM::var_select* vs) {
    if (!vs || !vs->Exprs() || vs->Exprs()->size() != 2) return false;
    auto av = dynamic_cast<const UHDM::array_var*>(vs->Actual_group());
    if (!av || !av->Typespec()) return false;
    auto oat = dynamic_cast<const UHDM::array_typespec*>(av->Typespec()->Actual_typespec());
    if (!oat || !oat->Elem_typespec()) return false;
    // ONE outer dimension: `res(i, j)` on a two-dimensional array is one
    // element select, not row then element (GhdlVests tc517, nvc vests1).
    size_t ndim = av->Ranges() && !av->Ranges()->empty() ? av->Ranges()->size()
                : (oat->Ranges() ? oat->Ranges()->size() : 1);
    if (ndim != 1) return false;
    auto iat = dynamic_cast<const UHDM::array_typespec*>(oat->Elem_typespec()->Actual_typespec());
    if (!iat || !iat->Elem_typespec() || !iat->Elem_typespec()->Actual_typespec()) return false;
    auto et = iat->Elem_typespec()->Actual_typespec();
    return et->UhdmType() != UHDM::uhdmbit_typespec && et->UhdmType() != UHDM::uhdmlogic_typespec;
}

// `v(i)(j)` of a function-local VHDL array whose element is an array of
// VECTORS (`type t_base is array (1 downto 0) of std_logic_vector(2 downto
// 0)`, GhdlGna issue301's trellis tables, #2427): the evaluator took the
// second index as a BIT of row i, so `v(i)(0) := s` wrote one bit and the
// table folded to garbage.  Both levels keep their lowest index at the LSB:
// element j of row i is at slot(i) * row_w + (j - low_j) * vec_w.  A third
// index selects a bit, or a slice, of that vector.
bool UhdmImporter::vhdl_local_aoa_vector_select(const UHDM::var_select* vs,
                                                const std::map<std::string, RTLIL::Const>& local_vars,
                                                int& off, int& w) {
    if (!vs || !is_vhdl_source(vs) || !vs->Exprs() || vs->Exprs()->size() < 2 || vs->Exprs()->size() > 3)
        return false;
    const std::string nm(vs->VpiName());
    auto av = dynamic_cast<const UHDM::array_var*>(vs->Actual_group());
    if (!av || !av->Typespec() || !array_local_element_widths.count(nm) || !local_vars.count(nm)) return false;
    auto oat = dynamic_cast<const UHDM::array_typespec*>(av->Typespec()->Actual_typespec());
    if (!oat || !oat->Elem_typespec()) return false;
    size_t ndim = av->Ranges() && !av->Ranges()->empty() ? av->Ranges()->size()
                : (oat->Ranges() ? oat->Ranges()->size() : 1);
    if (ndim != 1) return false;
    auto iat = dynamic_cast<const UHDM::array_typespec*>(oat->Elem_typespec()->Actual_typespec());
    if (!iat || !iat->Ranges() || iat->Ranges()->size() != 1 || !iat->Elem_typespec()) return false;
    auto et = dynamic_cast<const UHDM::logic_typespec*>(iat->Elem_typespec()->Actual_typespec());
    if (!et) return false;
    // The vector's own range: its low bound places a bit index.
    int vec_low = 0;
    if (et->Ranges() && et->Ranges()->size() == 1) {
        auto vr = (*et->Ranges())[0];
        RTLIL::Const vl = evaluate_single_operand(vr->Left_expr(), local_vars);
        RTLIL::Const vrr = evaluate_single_operand(vr->Right_expr(), local_vars);
        if (!vl.is_fully_def() || !vrr.is_fully_def()) return false;
        vec_low = std::min(vl.as_int(true), vrr.as_int(true));
    } else if (et->Ranges() && !et->Ranges()->empty()) {
        return false;
    }
    int vec_w = get_width_from_typespec(et, current_instance);
    if (vec_w <= 1) return false;   // an array of bits: the row-bit paths read it
    auto ir = (*iat->Ranges())[0];
    RTLIL::Const il = evaluate_single_operand(ir->Left_expr(), local_vars);
    RTLIL::Const irr = evaluate_single_operand(ir->Right_expr(), local_vars);
    if (!il.is_fully_def() || !irr.is_fully_def()) return false;
    int in_low = std::min(il.as_int(true), irr.as_int(true));
    int in_n = std::abs(il.as_int(true) - irr.as_int(true)) + 1;
    int row_w = array_local_element_widths.at(nm);
    if (row_w != in_n * vec_w) return false;
    RTLIL::Const i0 = evaluate_single_operand((*vs->Exprs())[0], local_vars);
    RTLIL::Const i1 = evaluate_single_operand((*vs->Exprs())[1], local_vars);
    if (!i0.is_fully_def() || !i1.is_fully_def()) return false;
    int slot = array_local_slot(nm, i0.as_int(true));
    int j = i1.as_int(true) - in_low;
    if (slot < 0 || j < 0 || j >= in_n) {
        off = INT_MIN / 2;   // out of range: written nowhere, read as X
        w = vec_w;
        return true;
    }
    off = slot * row_w + j * vec_w;
    w = vec_w;
    if (vs->Exprs()->size() == 3) {
        const UHDM::any* e2 = (*vs->Exprs())[2];
        if (e2->VpiType() == vpiPartSelect) {
            auto ps = any_cast<const part_select*>(e2);
            RTLIL::Const l = evaluate_single_operand(ps->Left_range(), local_vars);
            RTLIL::Const r = evaluate_single_operand(ps->Right_range(), local_vars);
            if (!l.is_fully_def() || !r.is_fully_def()) return false;
            int lo = std::min(l.as_int(true), r.as_int(true)) - vec_low;
            int sw = std::abs(l.as_int(true) - r.as_int(true)) + 1;
            if (lo < 0 || lo + sw > vec_w) return false;
            off += lo;
            w = sw;
        } else {
            RTLIL::Const k = evaluate_single_operand(e2, local_vars);
            if (!k.is_fully_def()) return false;
            int b = k.as_int(true) - vec_low;
            if (b < 0 || b >= vec_w) return false;
            off += b;
            w = 1;
        }
    }
    return true;
}

RTLIL::Const UhdmImporter::evaluate_function_call(const UHDM::function* func_def,
                                                  const std::vector<RTLIL::Const>& const_args,
                                                  std::map<std::string, RTLIL::Const>& output_params) {
    if (!func_def) {
        log_error("Function definition is null in evaluate_function_call\n");
        return RTLIL::Const();
    }
    // Clear any stale loop-control flags from a prior evaluation.
    func_loop_break_ = false;
    func_loop_continue_ = false;
    // A nested call's `return` ends the nested call only.
    struct ReturnedScope {
        bool& f; bool saved;
        explicit ReturnedScope(bool& r) : f(r), saved(r) { f = false; }
        ~ReturnedScope() { f = saved; }
    } returned_scope_(func_returned_);
    // Whether this result goes back to the evaluator (a call inside a
    // folded body) or to the reader; the body's own calls start clear.
    const bool nested_call = feval_nested_call_;
    feval_nested_call_ = false;
    // The shape of an aggregate this body returns is its own.
    struct FnRetDimsScope {
        std::vector<VhdlDim>& ref; std::vector<VhdlDim> saved;
        FnRetDimsScope(std::vector<VhdlDim>& r) : ref(r), saved(std::move(r)) { ref.clear(); }
        ~FnRetDimsScope() { ref = std::move(saved); }
    } fn_ret_dims_scope(fn_return_dims_);
    struct FnRetLayoutScope {
        bool& f; bool saved;
        explicit FnRetLayoutScope(bool& r) : f(r), saved(r) { f = false; }
        ~FnRetLayoutScope() { f = saved; }
    } fn_ret_layout_scope(fn_return_eval_layout_);
    feval_nested_result_dims_.clear();

    // A function over simulation-only state (an allocator or a shared
    // variable) has no value at elaboration (#2222).  Initialising a
    // PACKAGE constant (VUnit's `default_logger := get_logger("default")`),
    // it is not evaluated: the result is X and sim_state_call_ tells
    // import_package to leave the constant without a value.  Evaluated, the
    // call recursed without end.  In a design unit it is evaluated as
    // before: its value reaches the design.
    if (!module && vhdl_uses_simulation_state(func_def)) {
        warn_once(stringf("function '%s' uses simulation-only state (an allocator or a shared "
                          "variable): the package constant it initialises is left unevaluated\n",
                          std::string(func_def->VpiName()).c_str()));
        sim_state_call_ = true;
        int w = func_def->Return() ? get_width(func_def->Return(), current_instance) : 0;
        return RTLIL::Const(RTLIL::State::Sx, w > 0 ? w : 32);
    }

    // numeric_std's conversions are width / sign conversions, as on the
    // import path (expression.cpp): their bodies (aliases of the formal,
    // locals sized by a formal) are not interpreted (#2124).  The
    // extension follows the TYPE of the bound overload's first formal.
    if (is_ieee_subprogram(func_def) && !const_args.empty()) {
        std::string fn(func_def->VpiName());
        // SHIFT_LEFT / SHIFT_RIGHT / ROTATE_LEFT / ROTATE_RIGHT, as on the
        // import path (#2024): SHIFT_RIGHT of a SIGNED is arithmetic, the
        // other shifts fill with '0', a rotation is by COUNT mod length.
        // Their bodies (XSLL / XROL on a normalised alias) folded to 0, so a
        // ROM computed with them was all zeros (#2148).
        if (const_args.size() == 2 &&
            (fn == "shift_left" || fn == "shift_right" || fn == "rotate_left" || fn == "rotate_right")) {
            bool sgn = false;
            if (func_def->Io_decls() && !func_def->Io_decls()->empty()) {
                auto io = func_def->Io_decls()->at(0);
                if (io->Typespec() && io->Typespec()->Actual_typespec())
                    sgn = numeric_std_signed_ts(io->Typespec()->Actual_typespec(), false);
            }
            const RTLIL::Const& v = const_args[0];
            const int w = v.size();
            int64_t c = const_as_int64(const_args[1]);
            if (w > 0 && const_args[1].is_fully_def()) {
                if (c < 0) c = 0;
                const bool left = fn == "shift_left" || fn == "rotate_left";
                RTLIL::Const r(RTLIL::State::S0, w);
                if (fn.compare(0, 6, "rotate") == 0) {
                    const int m = (int)(c % w);
                    for (int i = 0; i < w; i++)
                        r.set(i, left ? v[(i - m + w) % w] : v[(i + m) % w]);
                } else {
                    const int m = (int)std::min<int64_t>(c, w);
                    const RTLIL::State fill = sgn && !left ? v[w - 1] : RTLIL::State::S0;
                    for (int i = 0; i < w; i++)
                        r.set(i, left ? (i >= m ? v[i - m] : RTLIL::State::S0)
                                      : (i + m < w ? v[i + m] : fill));
                }
                if (sgn) r.flags |= RTLIL::CONST_FLAG_SIGNED;
                return r;
            }
        }
        if (fn == "to_unsigned" || fn == "to_signed" || fn == "resize" || fn == "to_integer") {
            bool sgn = false;
            if (func_def->Io_decls() && !func_def->Io_decls()->empty()) {
                auto io = func_def->Io_decls()->at(0);
                if (io->Typespec() && io->Typespec()->Actual_typespec())
                    sgn = numeric_std_signed_ts(io->Typespec()->Actual_typespec(), true);
            }
            int n = fn == "to_integer" ? kVhdlIntegerWidth
                  : const_args.size() >= 2 ? (int)const_as_int64(const_args[1]) : 0;
            RTLIL::Const v = const_args[0];
            if (n > 0 && v.size() > 0 && n <= (1 << 24)) {
                RTLIL::Const r(RTLIL::State::S0, n);
                for (int i = 0; i < n; i++)
                    r.set(i, i < v.size() ? v[i] : (sgn ? v[v.size() - 1] : RTLIL::State::S0));
                // A narrowing resize of a SIGNED keeps the sign bit.
                if (fn == "resize" && sgn && n < v.size()) r.set(n - 1, v[v.size() - 1]);
                if (sgn) r.flags |= RTLIL::CONST_FLAG_SIGNED;
                return r;
            }
        }
    }

    // Recursion depth limit to prevent infinite loops
    static int recursion_depth = 0;
    // A step budget over one OUTERMOST evaluation: each loop is capped and
    // so is the recursion depth, but not their product.  GHDL issue615's
    // sincos() runs math_real's cos/sin bodies per element and the whole
    // evaluation is repeated per reference -- read_uhdm grew past 50 GB.
    // Past the budget the call is not a constant (X), like a too-deep
    // recursion.
    static bool outer_running = false;
    if (recursion_depth == 0 && !outer_running) {
        outer_running = true;
        feval_steps_ = 0;
        feval_over_budget_ = false;
        feval_unsupported_ = false;
        feval_image_unmodelled_ = false;
        RTLIL::Const r;
        feval_active_ = true;
        try {
            r = evaluate_function_call(func_def, const_args, output_params);
        } catch (...) { outer_running = false; feval_active_ = false; throw; }
        outer_running = false;
        feval_active_ = false;
        if (feval_over_budget_) {
            warn_once(stringf("compile-time evaluation of function '%s' exceeds %lld "
                              "statements; its value is not a constant",
                              std::string(func_def->VpiName()).c_str(),
                              (long long)kFevalStepBudget));
            r = RTLIL::Const(RTLIL::State::Sx, r.size() > 0 ? r.size() : 32);
        } else if (feval_unsupported_) {
            // An operation the evaluator cannot compute read as 0 and the
            // rest of the body folded on: math_real / float_pkg bodies
            // (`abs`) gave NvcRegress issue843's FFT weights as constant 0,
            // and its design read with them.  The value is unknown.
            warn_once(stringf("compile-time evaluation of function '%s' meets an operation "
                              "it does not model; its value is not a constant\n",
                              std::string(func_def->VpiName()).c_str()));
            r = RTLIL::Const(RTLIL::State::Sx, r.size() > 0 ? r.size() : 32);
        }
        if (feval_over_budget_ || feval_unsupported_) {
            feval_x_folds_++;
            feval_x_fn_ = std::string(func_def->VpiName());
        }
        return r;
    }
    // A function that recurses without end (`function crc` whose body
    // calls crc again on every path, GhdlGna bug021): no hardware
    // implements it, and the call quietly became a constant 0 (#2118).  The
    // read fails, naming the function, as an unbounded loop does.
    if (recursion_depth > 1000)
        log_error("function '%s' recurses without end: more than 1000 nested calls at "
                  "elaboration, so no hardware implements it\n",
                  std::string(func_def->VpiName()).c_str());
    recursion_depth++;

    std::string func_name = std::string(func_def->VpiName());
    log("Evaluating function %s at compile time\n", func_name.c_str());


    // Reset per-call state for function-local unpacked arrays.  The flat-
    // storage layout in `local_vars` is tracked in this map; keep it scoped
    // to a single call.
    auto saved_array_widths = array_local_element_widths;
    array_local_element_widths.clear();
    auto saved_vhdl_ranges = vhdl_local_ranges_;
    vhdl_local_ranges_.clear();
    auto saved_vhdl_elem_ranges = vhdl_local_elem_ranges_;
    vhdl_local_elem_ranges_.clear();
    auto saved_vhdl_null = vhdl_local_null_;
    vhdl_local_null_.clear();
    auto saved_array_dims = array_local_unpacked_dims;
    array_local_unpacked_dims.clear();
    auto saved_array_names = array_local_unpacked_names;
    array_local_unpacked_names.clear();
    auto saved_array_1d = array_local_1d_bounds;
    array_local_1d_bounds.clear();
    auto saved_decl_widths = local_declared_widths;
    local_declared_widths.clear();

    // Create local variable map and initialize with parameters
    std::map<std::string, RTLIL::Const> local_vars;
    
    // Helper: extract signedness from an io_decl/variable typespec
    auto typespec_is_signed = [](const UHDM::typespec* ts) -> bool {
        if (!ts) return false;
        switch (ts->UhdmType()) {
            case uhdmlogic_typespec:
                if (auto t = dynamic_cast<const UHDM::logic_typespec*>(ts)) return t->VpiSigned();
                break;
            case uhdmint_typespec:
                if (auto t = dynamic_cast<const UHDM::int_typespec*>(ts)) return t->VpiSigned();
                break;
            case uhdminteger_typespec:
                if (auto t = dynamic_cast<const UHDM::integer_typespec*>(ts)) return t->VpiSigned();
                break;
            case uhdmshort_int_typespec:
                if (auto t = dynamic_cast<const UHDM::short_int_typespec*>(ts)) return t->VpiSigned();
                break;
            case uhdmlong_int_typespec:
                if (auto t = dynamic_cast<const UHDM::long_int_typespec*>(ts)) return t->VpiSigned();
                break;
            case uhdmbyte_typespec:
                if (auto t = dynamic_cast<const UHDM::byte_typespec*>(ts)) return t->VpiSigned();
                break;
            case uhdmbit_typespec:
                if (auto t = dynamic_cast<const UHDM::bit_typespec*>(ts)) return t->VpiSigned();
                break;
            default:
                break;
        }
        return false;
    };

    // Map input parameters to their values, resizing each argument to the
    // formal parameter's declared width with sign- or zero-extension.
    // Without this, a narrow argument (e.g. an 8-bit slice passed to a
    // 24-bit input) would leave bitwise operations on `inp` operating at
    // the wrong width — e.g. `~inp` would produce only 8 bits.
    int arg_idx = 0;
    // The call's actual expressions, when this is the call the folding site
    // handed over (#2360).  Taken once: nested calls are not it.
    const UHDM::tf_call* call_exprs = (feval_call_ && feval_call_->UhdmType() == uhdmfunc_call &&
                                       any_cast<const func_call*>(feval_call_)->Function() == func_def)
                                          ? feval_call_ : nullptr;
    feval_call_ = nullptr;
    if (func_def->Io_decls()) {
        for (auto io : *func_def->Io_decls()) {
            if (io->VpiDirection() == vpiInput && arg_idx < (int)const_args.size()) {
                std::string param_name = std::string(io->VpiName());
                int formal_width = get_width(io, current_instance);
                if (formal_width <= 0) formal_width = const_args[arg_idx].size();
                // A VHDL formal of an unconstrained vector type (`arg :
                // unsigned`) takes the actual's width and range; measured by
                // its type it was 1 bit and truncated the argument (#2124).
                if (is_vhdl_source(io) && io->Typespec() &&
                    is_unconstrained_vector_ts(io->Typespec()->Actual_typespec())) {
                    formal_width = const_args[arg_idx].size();
                    std::pair<int, int> rng = {formal_width - 1, 0};
                    // The actual's own index range (#2360): a string literal
                    // or a positional aggregate is `0 to n-1` (the index
                    // subtype, natural, starts at 0, ascending); an object
                    // with a known range keeps it.  Taken as `n-1 downto 0`,
                    // `p(i)` read a literal's characters reversed.
                    const UHDM::any* act = (call_exprs && call_exprs->Tf_call_args() &&
                                            arg_idx < (int)call_exprs->Tf_call_args()->size())
                                               ? (*call_exprs->Tf_call_args())[arg_idx] : nullptr;
                    if (act && formal_width > 0) {
                        int al = 0, ar = 0;
                        auto c = dynamic_cast<const constant*>(act);
                        auto aop = dynamic_cast<const operation*>(act);
                        if ((c && !c->VpiDecompile().empty() && c->VpiDecompile()[0] == '"') ||
                            (aop && aop->VpiOpType() == vpiAssignmentPatternOp)) {
                            rng = {0, formal_width - 1};
                        } else if (!c && attribute_prefix_range(act, al, ar) &&
                                   std::abs(al - ar) + 1 == formal_width) {
                            rng = {al, ar};
                        }
                    }
                    vhdl_local_ranges_[std::string(io->VpiName())] = rng;
                    if (formal_width == 0) vhdl_local_null_.insert(std::string(io->VpiName()));
                }
                // ... and of the unconstrained STRING type: as many characters
                // as the actual, indexed 1 to n (a literal's index subtype is
                // positive).  Measured by its type it was ONE character, so
                // `str'length` was 1 and `for i in str'range` ran once
                // (#2278).  The literal holds its first character at the MSB;
                // the evaluator keeps an array's lowest index at the LSB.
                bool string_formal = false;
                if (is_vhdl_source(io) && io->Typespec())
                    if (auto st = dynamic_cast<const UHDM::string_typespec*>(io->Typespec()->Actual_typespec());
                        st && (!st->Ranges() || st->Ranges()->empty()) &&
                        const_args[arg_idx].size() >= 8 && const_args[arg_idx].size() % 8 == 0) {
                        formal_width = const_args[arg_idx].size();
                        string_formal = true;
                    }
                // ... and of an unconstrained ARRAY type (`v : integer_vector`,
                // `m : mat` with `mat` an array of bit_vector): the actual's
                // elements under the actual's index range.  Measured by its
                // type it was ONE element: `v(v'left)` on (5, 7) read 0, and
                // `m(m'left)` on (x"80", x"10") read 1 (#2386).  The actual,
                // an array object, arrives with its LOWEST index at the LSB,
                // as the evaluator keeps it (#2433).
                int unc_l = 0, unc_r = 0, unc_n = 0;
                if (is_vhdl_source(io) && io->Typespec())
                    if (auto uat = dynamic_cast<const UHDM::array_typespec*>(io->Typespec()->Actual_typespec());
                        uat && (!uat->Ranges() || uat->Ranges()->empty())) {
                        const UHDM::any* act = (call_exprs && call_exprs->Tf_call_args() &&
                                                arg_idx < (int)call_exprs->Tf_call_args()->size())
                                                   ? (*call_exprs->Tf_call_args())[arg_idx] : nullptr;
                        int al = 0, ar = 0, tot = const_args[arg_idx].size();
                        bool have_rng = act && act->UhdmType() == uhdmref_obj && attribute_prefix_range(act, al, ar);
                        bool act_null = false;
                        // A LOCAL of the calling folded body (`len(n)`, `n :
                        // ta(apple downto banana)`): the caller recorded its
                        // range, which attribute_prefix_range cannot see.
                        // Unmeasured, the formal took its ELEMENT type's width,
                        // the actual was cut to one element and `x'length`
                        // read its bit count (#2424).
                        if (!have_rng && act && act->UhdmType() == uhdmref_obj)
                            if (auto it = saved_vhdl_ranges.find(std::string(act->VpiName()));
                                it != saved_vhdl_ranges.end()) {
                                al = (int)it->second.first;
                                ar = (int)it->second.second;
                                act_null = saved_vhdl_null.count(std::string(act->VpiName())) > 0;
                                have_rng = true;
                            }
                        // an actual with no bits at all is a null array
                        if (have_rng && tot == 0) act_null = true;
                        if (have_rng && act_null) {
                            formal_width = 0;
                            vhdl_local_ranges_[std::string(io->VpiName())] = {al, ar};
                            vhdl_local_null_.insert(std::string(io->VpiName()));
                        } else if (have_rng) {
                            int n = std::abs(al - ar) + 1;
                            if (n >= 1 && tot > 0 && tot % n == 0) {
                                unc_l = al; unc_r = ar; unc_n = n;
                                formal_width = tot;
                                // The element's own range, from the actual's
                                // array type (`mat(0 to 1)(3 downto 0)`):
                                // `m(m'left)'length` read m's length (#2402).
                                int el = 0, er = 0;
                                if (vhdl_actual_elem_range(act, el, er) && std::abs(el - er) + 1 <= tot / n)
                                    vhdl_local_elem_ranges_[std::string(io->VpiName())] = {el, er};
                            }
                        }
                    }
                // ... and of a CONSTRAINED one-dimensional array type (`x :
                // ia3`, `ia3 is array (0 to 2) of integer`): its elements
                // under the type's range, as a local of that type is.  Not
                // registered, `x(1)` read BIT 1 of the formal (#2344).
                int64_t con_l = 0, con_r = 0;
                int con_n = 0;
                if (unc_n == 0 && is_vhdl_source(io) && io->Typespec())
                    if (auto cat = dynamic_cast<const UHDM::array_typespec*>(io->Typespec()->Actual_typespec());
                        cat && cat->Ranges() && cat->Ranges()->size() == 1 && cat->Elem_typespec() &&
                        cat->Elem_typespec()->Actual_typespec()) {
                        const UHDM::range* rg = (*cat->Ranges())[0];
                        RTLIL::Const lc = rg->Left_expr() ? evaluate_single_operand(rg->Left_expr(), local_vars) : RTLIL::Const();
                        RTLIL::Const rc = rg->Right_expr() ? evaluate_single_operand(rg->Right_expr(), local_vars) : RTLIL::Const();
                        int ew = get_width_from_typespec(cat->Elem_typespec()->Actual_typespec(), current_instance);
                        if (lc.size() && rc.size() && lc.is_fully_def() && rc.is_fully_def() && ew > 1) {
                            int64_t l = const_as_int64(lc), r = const_as_int64(rc);
                            int64_t n = std::llabs(l - r) + 1;
                            if (n > 1 && n * ew == formal_width && n <= (1 << 24) &&
                                std::min(l, r) >= INT_MIN && std::max(l, r) <= INT_MAX) {
                                con_l = l; con_r = r; con_n = (int)n;
                            }
                        }
                    }
                bool formal_signed = false;
                if (io->Typespec() && io->Typespec()->Actual_typespec())
                    formal_signed = typespec_is_signed(io->Typespec()->Actual_typespec());

                RTLIL::Const arg = const_args[arg_idx++];
                if (arg.size() != formal_width) {
                    RTLIL::SigSpec sig(arg);
                    if (sig.size() < formal_width)
                        sig.extend_u0(formal_width, formal_signed);
                    else
                        sig = sig.extract(0, formal_width);
                    arg = sig.as_const();
                }
                // Tag the argument's signedness via CONST_FLAG_SIGNED so it
                // propagates through copy assignments (e.g. `f = inp`) in the
                // body — needed for SV-style assignment widening at the end.
                if (formal_signed) arg.flags |= RTLIL::CONST_FLAG_SIGNED;
                if (string_formal) {
                    int n = arg.size() / 8;
                    RTLIL::Const rev = arg;
                    for (int k = 0; k < n; k++)
                        for (int b = 0; b < 8; b++)
                            rev.set(k * 8 + b, arg[(n - 1 - k) * 8 + b]);
                    arg = rev;
                    array_local_element_widths[param_name] = 8;
                    array_local_unpacked_names.insert(param_name);
                    array_local_1d_bounds[param_name] = {1, n};
                    vhdl_local_ranges_[param_name] = {1, n};
                }
                if (unc_n > 0 && arg.size() == formal_width) {
                    int ew = formal_width / unc_n;
                    // The actual is an object -- a signal, a variable, or a
                    // constant (#2438) -- its LOWEST index at the LSB, which is the
                    // evaluator's layout already.  Reversed for a descending
                    // actual, dv + ev on (3 downto 1) objects read x(1) as
                    // dv(3) (#2433).
                    array_local_element_widths[param_name] = ew;
                    array_local_unpacked_names.insert(param_name);
                    array_local_1d_bounds[param_name] = {std::min(unc_l, unc_r), unc_n};
                    vhdl_local_ranges_[param_name] = {unc_l, unc_r};
                }
                if (con_n > 0 && arg.size() == formal_width) {
                    array_local_element_widths[param_name] = formal_width / con_n;
                    array_local_unpacked_names.insert(param_name);
                    array_local_1d_bounds[param_name] = {(int)std::min(con_l, con_r), con_n};
                    vhdl_local_ranges_[param_name] = {con_l, con_r};
                }
                local_vars[param_name] = arg;
                // A packed multi-dim FORMAL (`bit [N-1:0][15:0] sub_n_list`)
                // needs its inner element width registered exactly like a
                // local, or `sub[i-1]` inside the body reads ONE bit.
                // rggen_or_reducer's get_offset_list takes SUB_N_LIST that
                // way and folded OFFSET_LIST to all zeros, so the reducer
                // read entries 0..2 for every slot and lost entries 3 and 4
                // (block_0 / block_1 / uart_csr readback muxes, N >= 5).
                if (io->Typespec() && io->Typespec()->Actual_typespec()) {
                    const UHDM::typespec* fts = io->Typespec()->Actual_typespec();
                    const UHDM::VectorOfrange* rgs = nullptr;
                    const UHDM::ref_typespec* elem = nullptr;
                    if (fts->UhdmType() == uhdmlogic_typespec) {
                        auto lt = any_cast<const UHDM::logic_typespec*>(fts);
                        rgs = lt->Ranges(); elem = lt->Elem_typespec();
                    } else if (fts->UhdmType() == uhdmbit_typespec) {
                        rgs = any_cast<const UHDM::bit_typespec*>(fts)->Ranges();
                    }
                    int inner_w = 0;
                    if (rgs && rgs->size() >= 2) {
                        auto ri = rgs->at(rgs->size() - 1);
                        if (ri->Left_expr() && ri->Right_expr()) {
                            int l = evaluate_single_operand(ri->Left_expr(), local_vars).as_int();
                            int r = evaluate_single_operand(ri->Right_expr(), local_vars).as_int();
                            inner_w = std::abs(l - r) + 1;
                        }
                    } else if (elem && elem->Actual_typespec()) {
                        inner_w = get_width_from_typespec(elem->Actual_typespec(), current_instance);
                    }
                    if (inner_w > 1 && inner_w < formal_width)
                        array_local_element_widths[param_name] = inner_w;
                }
                log("  Setting input parameter %s = %s (formal_width=%d, signed=%d)\n",
                    param_name.c_str(), arg.as_string().c_str(),
                    formal_width, (int)formal_signed);
            } else if (io->VpiDirection() == vpiOutput) {
                // Initialize output parameters with the formal width
                std::string param_name = std::string(io->VpiName());
                int width = get_width(io, current_instance);
                if (width <= 0) width = 32;
                local_vars[param_name] = RTLIL::Const(0, width);
            }
        }
    }

    // Initialize function return value with actual width from return type
    int ret_width = 32; // Default 32-bit
    bool ret_signed = false;
    bool ret_vec_unsized = false;
    if (func_def->Return()) {
        ret_width = get_width(func_def->Return(), current_instance);
        // A VHDL unconstrained return (a vector sized by its argument, a
        // string sized by its literals) measures one bit by its type.
        std::vector<RTLIL::SigSpec> sargs(const_args.begin(), const_args.end());
        if (int uw = vhdl_unconstrained_return_width(func_def, sargs); uw > 0)
            ret_width = uw;
        else
            ret_vec_unsized = func_def->Return()->Typespec() &&
                              is_unconstrained_vector_ts(func_def->Return()->Typespec()->Actual_typespec());
        if (ret_width <= 0) ret_width = 32;
        if (func_def->Return()->Typespec() && func_def->Return()->Typespec()->Actual_typespec())
            ret_signed = typespec_is_signed(func_def->Return()->Typespec()->Actual_typespec());
    }
    // A VHDL function returning an UNCONSTRAINED array type (`return
    // ArrayType` for a generic `array (type is range <>) of ...`) returns
    // whatever its `return` hands over: a local `ArrayType(1 to Size)` is
    // sized by the call.  Its type measures one element, and the result
    // was clamped to it (#2269, Vhdl2019Cob issue1460).
    bool ret_unconstrained = false;
    const UHDM::VectorOfrange* ret_ranges_override = nullptr;
    // ... and an unconstrained VECTOR type the return width rules could not
    // size (`return m(m'left)` with `m` an array of bit_vector, #2386): it
    // measured one bit and the element was clamped to it.
    if (is_vhdl_source(func_def) && ret_vec_unsized) ret_unconstrained = true;
    if (is_vhdl_source(func_def) && func_def->Return() && func_def->Return()->Typespec()) {
        if (auto rat = dynamic_cast<const UHDM::array_typespec*>(func_def->Return()->Typespec()->Actual_typespec()))
            ret_unconstrained = !rat->Ranges() || rat->Ranges()->empty();
        // `return string` whose returns are not all literals of one length
        // (`return prefix`): sized by the value, not the one-character type.
        else if (auto rstr = dynamic_cast<const UHDM::string_typespec*>(func_def->Return()->Typespec()->Actual_typespec()))
            ret_unconstrained = !rstr->Ranges() || rstr->Ranges()->empty();
        else if (auto rst = dynamic_cast<const UHDM::struct_typespec*>(func_def->Return()->Typespec()->Actual_typespec());
                 rst && rst->Members()) {
            // A record with an UNCONSTRAINED element (`prefix : string`)
            // is sized by the value returned (nvc issue852's init).
            for (auto m : *rst->Members()) {
                const UHDM::typespec* mt = m->Typespec() ? m->Typespec()->Actual_typespec() : nullptr;
                if (auto s2 = dynamic_cast<const UHDM::string_typespec*>(mt))
                    ret_unconstrained |= !s2->Ranges() || s2->Ranges()->empty();
                else if (auto a2 = dynamic_cast<const UHDM::array_typespec*>(mt))
                    ret_unconstrained |= !a2->Ranges() || a2->Ranges()->empty();
            }
        }
    }
    local_vars[func_name] = RTLIL::Const(0, ret_width);

    // The VALUE generics of a generic subprogram instance (`function add1
    // is new adder generic map (t => integer, n => 1)`) are the instance's
    // param_assigns.  Unseeded, a reference to `n` fell through to the
    // module-parameter lookup and read 0: add1(1) folded to 1, and a
    // recursive `fact` never reached its base case `n < one` (#2198).
    if (func_def->Param_assigns() && is_vhdl_source(func_def)) {
        for (auto pa : *func_def->Param_assigns()) {
            if (!pa || !pa->Lhs() || !pa->Rhs()) continue;
            std::string pn(pa->Lhs()->VpiName());
            if (pn.empty() || local_vars.count(pn)) continue;
            // A function-local MULTI-dim constant table (`type branch is
            // array (remains, bit) of remains; constant br_table : branch :=
            // (r0 => ('0' => r0, '1' => r1), ...)`, GhdlGna func_test3 mod5):
            // one nested aggregate per dimension, laid out row-major as the
            // evaluator keeps every multi-dim local (array_local_unpacked_dims,
            // flat_unpacked_index).  Surelog folds an enumeration index range to
            // its positions and names an enum choice by its position; a `bit`
            // choice arrives as the character literal '0' / '1'.  The
            // aggregate was an operation the evaluator does not model, so the
            // whole call folded to X (#2425).
            if (auto agg = dynamic_cast<const operation*>(pa->Rhs());
                agg && agg->VpiOpType() == vpiAssignmentPatternOp)
                if (auto prm = dynamic_cast<const parameter*>(pa->Lhs()); prm && prm->Typespec())
                    if (auto pat = dynamic_cast<const array_typespec*>(prm->Typespec()->Actual_typespec());
                        pat && pat->Ranges() && pat->Ranges()->size() >= 2 && pat->Elem_typespec() &&
                        pat->Elem_typespec()->Actual_typespec()) {
                        const typespec* ets = pat->Elem_typespec()->Actual_typespec();
                        int ew = get_width_from_typespec(ets, current_instance);
                        std::vector<std::pair<int64_t, int64_t>> lr;   // (left, right) per dimension
                        for (auto rg : *pat->Ranges()) {
                            RTLIL::Const lc = rg->Left_expr() ? evaluate_single_operand(rg->Left_expr(), local_vars) : RTLIL::Const();
                            RTLIL::Const rc = rg->Right_expr() ? evaluate_single_operand(rg->Right_expr(), local_vars) : RTLIL::Const();
                            if (!lc.size() || !rc.size() || !lc.is_fully_def() || !rc.is_fully_def()) { lr.clear(); break; }
                            lr.push_back({const_as_int64(lc), const_as_int64(rc)});
                        }
                        int64_t total = lr.empty() ? 0 : 1;
                        for (auto& d : lr) total *= std::llabs(d.first - d.second) + 1;
                        if (ew > 0 && total > 0 && total * ew <= (1 << 24)) {
                            const bool esg = is_typespec_signed(ets) || is_vhdl_integer_ts(ets);
                            const int nd = (int)lr.size();
                            std::vector<int64_t> stride(nd, 1);
                            for (int d = nd - 2; d >= 0; d--)
                                stride[d] = stride[d + 1] * (std::llabs(lr[d + 1].first - lr[d + 1].second) + 1);
                            std::vector<RTLIL::Const> el(total);
                            // a choice's index: a position, or a bit / character literal
                            auto choice_index = [](std::string nm, int64_t& k) {
                                if (nm.size() == 3 && nm[0] == '\'' && nm[2] == '\'') {
                                    if (nm[1] != '0' && nm[1] != '1') return false;
                                    k = nm[1] - '0';
                                    return true;
                                }
                                char* endp = nullptr;
                                k = nm.empty() ? 0 : std::strtoll(nm.c_str(), &endp, 10);
                                return !nm.empty() && endp && !*endp;
                            };
                            std::function<bool(const any*, int, int64_t)> fill = [&](const any* e, int d, int64_t base) -> bool {
                                if (d == nd) {
                                    RTLIL::Const c = e->VpiType() == vpiOperation
                                                         ? evaluate_operation_const(any_cast<const operation*>(e), local_vars)
                                                         : evaluate_single_operand(e, local_vars);
                                    if (c.size() == 0 || !c.is_fully_def()) return false;
                                    RTLIL::SigSpec sg(c);
                                    if (sg.size() < ew) sg.extend_u0(ew, esg); else sg = sg.extract(0, ew);
                                    el[base] = sg.as_const();
                                    return true;
                                }
                                auto op = dynamic_cast<const operation*>(e);
                                if (!op || op->VpiOpType() != vpiAssignmentPatternOp || !op->Operands()) return false;
                                const int64_t l = lr[d].first, r = lr[d].second, n = std::llabs(l - r) + 1;
                                const int64_t lo = std::min(l, r);
                                std::vector<bool> set(n, false);
                                const any* others = nullptr;
                                int64_t pos = 0;
                                for (auto o : *op->Operands()) {
                                    int64_t off;
                                    const any* v = o;
                                    if (auto tp = dynamic_cast<const tagged_pattern*>(o)) {
                                        std::string nm(tp->VpiName());
                                        if (nm.empty() && tp->Typespec() && tp->Typespec()->Actual_typespec())
                                            nm = std::string(tp->Typespec()->Actual_typespec()->VpiName());
                                        if (!tp->Pattern()) return false;
                                        v = tp->Pattern();
                                        if (nm == "default" || nm == "others") { others = v; continue; }
                                        int64_t k;
                                        if (!choice_index(nm, k) || k < lo || k >= lo + n) return false;
                                        off = k - lo;
                                    } else {
                                        if (pos >= n) return false;
                                        off = l <= r ? pos : n - 1 - pos;   // the pos-th choice from the LEFT
                                        pos++;
                                    }
                                    if (!fill(v, d + 1, base + off * stride[d])) return false;
                                    set[off] = true;
                                }
                                for (int64_t off = 0; off < n; off++)
                                    if (!set[off] && (!others || !fill(others, d + 1, base + off * stride[d])))
                                        return false;
                                return true;
                            };
                            if (fill(agg, 0, 0)) {
                                RTLIL::Const::Builder bld;
                                for (auto& c : el)
                                    for (int b = 0; b < ew; b++) bld.push_back(c[b]);
                                local_vars[pn] = bld.build();
                                array_local_element_widths[pn] = ew;
                                std::vector<std::pair<int,int>> dims;
                                for (auto& d : lr)
                                    dims.push_back({(int)(std::llabs(d.first - d.second) + 1), (int)std::min(d.first, d.second)});
                                array_local_unpacked_dims[pn] = dims;
                                continue;
                            }
                        }
                    }
            // A function-local ARRAY constant with an aggregate value
            // (`constant two : integer_vector(0 to 1) := (init + 1, init +
            // 2);`): laid out against its type, then kept as the evaluator
            // keeps every array local, its lowest index at the low end.  The
            // aggregate was an operation the evaluator does not model, so the
            // whole call folded to X (#2286 (a)).
            if (auto agg = dynamic_cast<const operation*>(pa->Rhs());
                agg && agg->VpiOpType() == vpiAssignmentPatternOp)
                if (auto prm = dynamic_cast<const parameter*>(pa->Lhs()); prm && prm->Typespec())
                    if (auto pat = dynamic_cast<const array_typespec*>(prm->Typespec()->Actual_typespec());
                        pat && pat->Ranges() && pat->Ranges()->size() == 1 && pat->Elem_typespec() &&
                        pat->Elem_typespec()->Actual_typespec()) {
                        const range* rg = (*pat->Ranges())[0];
                        RTLIL::Const lc = rg->Left_expr() ? evaluate_single_operand(rg->Left_expr(), local_vars) : RTLIL::Const();
                        RTLIL::Const rc = rg->Right_expr() ? evaluate_single_operand(rg->Right_expr(), local_vars) : RTLIL::Const();
                        int ew = get_width_from_typespec(pat->Elem_typespec()->Actual_typespec(), current_instance);
                        if (lc.size() && rc.size() && lc.is_fully_def() && rc.is_fully_def() && ew > 0) {
                            int64_t l = const_as_int64(lc), r = const_as_int64(rc);
                            int n = (int)(std::llabs(l - r) + 1);
                            // Each choice evaluated on its own and placed at its
                            // index: positional, `k => e` and `others => e`.
                            const bool esg = is_typespec_signed(pat->Elem_typespec()->Actual_typespec()) ||
                                             is_vhdl_integer_ts(pat->Elem_typespec()->Actual_typespec());
                            auto elem = [&](const any* e) {
                                RTLIL::Const c = e->VpiType() == vpiOperation
                                                     ? evaluate_operation_const(any_cast<const operation*>(e), local_vars)
                                                     : evaluate_single_operand(e, local_vars);
                                if (c.size() == 0) return c;
                                RTLIL::SigSpec sg(c);
                                if (sg.size() < ew) sg.extend_u0(ew, esg); else sg = sg.extract(0, ew);
                                return sg.as_const();
                            };
                            const int64_t lo = std::min(l, r);
                            std::vector<RTLIL::Const> el(n);
                            RTLIL::Const others;
                            bool ok = true;
                            int pos = 0;
                            for (auto o : *agg->Operands()) {
                                if (auto tp = dynamic_cast<const tagged_pattern*>(o)) {
                                    std::string nm(tp->VpiName());
                                    if (nm.empty() && tp->Typespec() && tp->Typespec()->Actual_typespec())
                                        nm = std::string(tp->Typespec()->Actual_typespec()->VpiName());
                                    if (!tp->Pattern()) { ok = false; break; }
                                    RTLIL::Const c = elem(tp->Pattern());
                                    if (c.size() == 0) { ok = false; break; }
                                    if (nm == "default" || nm == "others") { others = c; continue; }
                                    // a position, or a `bit` choice ('0' / '1': `array
                                    // (bit) of character`, NvcUnit constarr)
                                    char* endp = nullptr;
                                    long long k = 0;
                                    bool kok;
                                    if (nm.size() == 3 && nm[0] == '\'' && nm[2] == '\'') {
                                        kok = nm[1] == '0' || nm[1] == '1';
                                        k = nm[1] - '0';
                                    } else {
                                        k = nm.empty() ? 0 : std::strtoll(nm.c_str(), &endp, 10);
                                        kok = !nm.empty() && endp && !*endp;
                                    }
                                    if (!kok || k < lo || k >= lo + n) { ok = false; break; }
                                    el[k - lo] = c;
                                } else {
                                    RTLIL::Const c = elem(o);
                                    if (c.size() == 0 || pos >= n) { ok = false; break; }
                                    // the pos-th choice is the pos-th element from the LEFT
                                    el[l <= r ? pos : n - 1 - pos] = c;
                                    pos++;
                                }
                            }
                            RTLIL::Const v;
                            if (ok) {
                                RTLIL::Const::Builder bld;
                                for (int k = 0; k < n; k++) {
                                    const RTLIL::Const& c = el[k].size() ? el[k] : others;
                                    if (c.size() != ew) { ok = false; break; }
                                    for (int b = 0; b < ew; b++) bld.push_back(c[b]);
                                }
                                if (ok) v = bld.build();
                            }
                            if (v.size() == n * ew) {
                                local_vars[pn] = v;
                                array_local_element_widths[pn] = ew;
                                array_local_unpacked_names.insert(pn);
                                array_local_1d_bounds[pn] = {(int)std::min(l, r), n};
                                vhdl_local_ranges_[pn] = {l, r};
                                continue;
                            }
                        }
                    }
            // A function-local VECTOR constant filled by `(others => b)`
            // (`constant c : x'element := (others => '1')`, #2405): Surelog
            // types it `std_logic_vector(x(x'left)'left downto
            // x(x'left)'right)`, the ELEMENT of an unconstrained array
            // formal, whose width only this call's actual fixes -- the
            // same shape as a `variable c : x'element` below.  The aggregate
            // was an operation the evaluator does not model, so the call
            // folded to X.
            if (auto agg = dynamic_cast<const operation*>(pa->Rhs());
                agg && agg->VpiOpType() == vpiAssignmentPatternOp && agg->Operands() &&
                agg->Operands()->size() == 1)
                if (auto tp = dynamic_cast<const tagged_pattern*>((*agg->Operands())[0]); tp && tp->Pattern())
                    if (auto prm = dynamic_cast<const parameter*>(pa->Lhs()); prm && prm->Typespec()) {
                        std::string nm(tp->VpiName());
                        if (nm.empty() && tp->Typespec() && tp->Typespec()->Actual_typespec())
                            nm = std::string(tp->Typespec()->Actual_typespec()->VpiName());
                        const VectorOfrange* rgs = nullptr;
                        const typespec* vts = prm->Typespec()->Actual_typespec();
                        if (auto bt = dynamic_cast<const bit_typespec*>(vts)) rgs = bt->Ranges();
                        else if (auto lt = dynamic_cast<const logic_typespec*>(vts)) rgs = lt->Ranges();
                        if ((nm == "default" || nm == "others") && rgs && rgs->size() == 1) {
                            auto elem_formal_width = [&](const any* b) -> int {
                                auto an = dynamic_cast<const attribute_name*>(b);
                                if (!an) return 0;
                                auto bs = dynamic_cast<const bit_select*>(an->Prefix());
                                if (!bs || !dynamic_cast<const io_decl*>(bs->Actual_group())) return 0;
                                std::string fn(bs->VpiName());
                                auto ew = array_local_element_widths.find(fn);
                                if (ew == array_local_element_widths.end() || !array_local_unpacked_names.count(fn)) return 0;
                                return ew->second;
                            };
                            const range* rg = (*rgs)[0];
                            int w = 0;
                            int wl = elem_formal_width(rg->Left_expr()), wr = elem_formal_width(rg->Right_expr());
                            if (wl > 0 && wl == wr) {
                                w = wl;
                            } else {
                                RTLIL::Const lc = rg->Left_expr() ? evaluate_single_operand(rg->Left_expr(), local_vars) : RTLIL::Const();
                                RTLIL::Const rc = rg->Right_expr() ? evaluate_single_operand(rg->Right_expr(), local_vars) : RTLIL::Const();
                                if (lc.size() && rc.size() && lc.is_fully_def() && rc.is_fully_def())
                                    w = (int)(std::llabs(const_as_int64(lc) - const_as_int64(rc)) + 1);
                            }
                            RTLIL::Const b = tp->Pattern()->VpiType() == vpiOperation
                                                 ? evaluate_operation_const(any_cast<const operation*>(tp->Pattern()), local_vars)
                                                 : evaluate_single_operand(tp->Pattern(), local_vars);
                            if (w > 0 && b.size() >= 1 && b.is_fully_def()) {
                                local_vars[pn] = RTLIL::Const(b[0], w);
                                local_declared_widths[pn] = w;
                                continue;
                            }
                        }
                    }
            RTLIL::Const v = pa->Rhs()->VpiType() == vpiOperation
                ? evaluate_operation_const(any_cast<const operation*>(pa->Rhs()), local_vars)
                : evaluate_single_operand(pa->Rhs(), local_vars);
            if (!v.empty()) local_vars[pn] = v;
            // A constrained ARRAY constant given a call's value (`constant x
            // : int_array(1 to 3) := get_array;`): the nested call hands its
            // result over in the evaluator's array layout, and the constant
            // keeps it as an array local.  Stored as a bare vector, x(1)
            // selected BIT 1 of it (#2430).
            if (!v.empty() && is_vhdl_source(func_def) && pa->Rhs()->VpiType() == vpiFuncCall)
                if (auto prm = dynamic_cast<const parameter*>(pa->Lhs()); prm && prm->Typespec())
                    if (auto pat = dynamic_cast<const array_typespec*>(prm->Typespec()->Actual_typespec());
                        pat && pat->Ranges() && pat->Ranges()->size() == 1 && pat->Elem_typespec() &&
                        pat->Elem_typespec()->Actual_typespec() &&
                        !dynamic_cast<const array_typespec*>(pat->Elem_typespec()->Actual_typespec())) {
                        const range* rg = (*pat->Ranges())[0];
                        RTLIL::Const lc = rg->Left_expr() ? evaluate_single_operand(rg->Left_expr(), local_vars) : RTLIL::Const();
                        RTLIL::Const rc = rg->Right_expr() ? evaluate_single_operand(rg->Right_expr(), local_vars) : RTLIL::Const();
                        int ew = get_width_from_typespec(pat->Elem_typespec()->Actual_typespec(), current_instance);
                        if (lc.size() && rc.size() && lc.is_fully_def() && rc.is_fully_def() && ew > 0) {
                            int64_t l = const_as_int64(lc), r = const_as_int64(rc);
                            int n = (int)(std::llabs(l - r) + 1);
                            if (n > 1 && v.size() == n * ew) {
                                array_local_element_widths[pn] = ew;
                                array_local_unpacked_names.insert(pn);
                                array_local_1d_bounds[pn] = {(int)std::min(l, r), n};
                                vhdl_local_ranges_[pn] = {l, r};
                            }
                        }
                    }
        }
    }

    // Seed function-local variables that carry a declaration initializer
    // (`logic [4:0][1:0] c = 10'h100`) so the body reads the right value
    // (SelectGivenBySelectOnParameterInFunction).
    if (func_def->Variables()) {
        for (auto var : *func_def->Variables()) {
            std::string var_name = std::string(var->VpiName());
            if (var_name == func_name || local_vars.count(var_name)) continue;
            // Function-scope locals (a non-ANSI function's `reg [63:0]
            // tbl [0:3];` after its `input` items) are declared like
            // block-scope ones: storage width and element geometry.
            int width = declare_function_local(var, local_vars);
            local_vars[var_name] = RTLIL::Const(0, width);
            // #2420: a VHDL local with no initialiser starts at its type's
            // implicit value (LRM 6.4.2.3, as a signal does): 'U' for
            // std_ulogic and its vectors -- an X here, which the evaluator
            // refuses to order, compute or branch on -- and the left bound
            // of an integer subtype.  It started at 0: an `unsigned(3 downto
            // 0)` never assigned compared `< 3` TRUE (nvc: metavalue, FALSE).
            // An unranged integer's 'left is not pinned to 32 or 64 bits
            // here: undefined.
            if (is_vhdl_source(var) && width > 0)
                if (auto vv = dynamic_cast<const UHDM::variables*>(var); vv && !vv->Expr())
                    if (const UHDM::typespec* dts = var->Typespec() ? var->Typespec()->Actual_typespec() : nullptr) {
                        const UHDM::VectorOfrange* irs = nullptr;
                        bool is_int = false;
                        if (auto it = dynamic_cast<const UHDM::int_typespec*>(dts)) { is_int = true; irs = it->Ranges(); }
                        else if (dynamic_cast<const UHDM::integer_typespec*>(dts)) is_int = true;
                        RTLIL::Const dv;
                        if (is_int && (!irs || irs->empty()))
                            local_vars[var_name] = RTLIL::Const(RTLIL::State::Sx, width);
                        else if (auto dat = dynamic_cast<const UHDM::array_typespec*>(dts);
                                 dat && array_local_element_widths.count(var_name) && dat->Elem_typespec() &&
                                 dat->Elem_typespec()->Actual_typespec()) {
                            // An array local: each element at the width the
                            // call gave it.  Measured by its type alone
                            // (`bit_vector(dataw - 1 downto 0)`), the
                            // element's range named a formal the module does
                            // not have, which became a wire.
                            int ew = array_local_element_widths.at(var_name);
                            RTLIL::Const ec;
                            if (ew > 0 && width % ew == 0 &&
                                vhdl_implicit_default(dat->Elem_typespec()->Actual_typespec(), ew, ec) &&
                                ec.size() == ew) {
                                std::vector<RTLIL::State> bits;
                                for (int k = 0; k < width / ew; k++)
                                    for (int i = 0; i < ew; i++) bits.push_back(ec[i]);
                                local_vars[var_name] = RTLIL::Const(bits);
                            }
                        } else if (vhdl_implicit_default(dts, width, dv) && dv.size() == width)
                            local_vars[var_name] = dv;
                    }
            // A VHDL local of an unconstrained vector type (`variable res :
            // m'element`, which Surelog resolves to m's element subtype, a
            // bare bit_vector): it is as wide as what it is assigned, not
            // the type's one bit (#2386).
            bool unsized_vec = is_vhdl_source(var) && var->Typespec() &&
                               is_unconstrained_vector_ts(var->Typespec()->Actual_typespec());
            // Surelog gives it the range `m(m'left)'left to m(m'left)'right`:
            // an ELEMENT of an unconstrained array formal, whose width the
            // formal's actual fixed.  Read as unresolved attributes it was
            // two bits.
            if (is_vhdl_source(var) && var->Typespec() && var->Typespec()->Actual_typespec()) {
                const UHDM::VectorOfrange* rgs = nullptr;
                const UHDM::typespec* vts = var->Typespec()->Actual_typespec();
                if (auto bt = dynamic_cast<const UHDM::bit_typespec*>(vts)) rgs = bt->Ranges();
                else if (auto lt = dynamic_cast<const UHDM::logic_typespec*>(vts)) rgs = lt->Ranges();
                if (rgs && rgs->size() == 1) {
                    auto elem_formal_width = [&](const UHDM::any* b) -> int {
                        auto an = dynamic_cast<const UHDM::attribute_name*>(b);
                        if (!an) return 0;
                        auto bs = dynamic_cast<const UHDM::bit_select*>(an->Prefix());
                        if (!bs || !dynamic_cast<const UHDM::io_decl*>(bs->Actual_group())) return 0;
                        std::string fn(bs->VpiName());
                        auto ew = array_local_element_widths.find(fn);
                        if (ew == array_local_element_widths.end() || !array_local_unpacked_names.count(fn)) return 0;
                        return ew->second;
                    };
                    const UHDM::range* rg = (*rgs)[0];
                    int wl = elem_formal_width(rg->Left_expr()), wr = elem_formal_width(rg->Right_expr());
                    if (wl > 0 && wl == wr) {
                        width = wl;
                        local_vars[var_name] = RTLIL::Const(0, width);
                    }
                }
            }
            if (width > 0 && !unsized_vec) local_declared_widths[var_name] = width;
            // A VHDL RECORD local with a record constraint over the formals
            // (`mc : rec(prefix(1 to prefix'length), memory(0 to
            // memory_size - 1))`, VHDL-2008): its fields are sized by the
            // typespec code, which cannot see the formals, so the local is
            // laid out at the wrong field widths and the fold's fields land
            // at the wrong offsets of the target (nvc issue852's init(8):
            // a prefix bit read in mc.memory).  The fold is not a constant.
            if (is_vhdl_source(var))
                if (auto ex = dynamic_cast<const UHDM::expr*>(var); ex && ex->Typespec())
                    if (auto st = dynamic_cast<const UHDM::struct_typespec*>(ex->Typespec()->Actual_typespec());
                        st && st->Members()) {
                        auto nonconst = [](const UHDM::VectorOfrange* rs) {
                            if (!rs) return false;
                            for (auto r : *rs)
                                for (auto b : {(const UHDM::any*)r->Left_expr(), (const UHDM::any*)r->Right_expr()})
                                    if (b && b->UhdmType() != UHDM::uhdmconstant) return true;
                            return false;
                        };
                        bool any_dep = false;
                        for (auto m : *st->Members()) {
                            const UHDM::typespec* mt = m->Typespec() ? m->Typespec()->Actual_typespec() : nullptr;
                            if (auto s2 = dynamic_cast<const UHDM::string_typespec*>(mt)) any_dep |= nonconst(s2->Ranges());
                            else if (auto a2 = dynamic_cast<const UHDM::array_typespec*>(mt)) any_dep |= nonconst(a2->Ranges());
                        }
                        // Measure each field against the actuals: a string
                        // counts 8-bit characters, an array its element
                        // width; the LAST field sits at the LSB, as in the
                        // record signal the fold initialises.
                        std::vector<VhdlRecLocalField> fields;
                        bool ok = any_dep;
                        for (auto m : *st->Members()) {
                            if (!ok) break;
                            const UHDM::typespec* mt = m->Typespec() ? m->Typespec()->Actual_typespec() : nullptr;
                            const UHDM::VectorOfrange* rs = nullptr;
                            int ew = 0;
                            if (auto s2 = dynamic_cast<const UHDM::string_typespec*>(mt)) {
                                rs = s2->Ranges();
                                ew = 8;
                            } else if (auto a2 = dynamic_cast<const UHDM::array_typespec*>(mt)) {
                                rs = a2->Ranges();
                                if (a2->Elem_typespec() && a2->Elem_typespec()->Actual_typespec())
                                    ew = get_width_from_typespec(a2->Elem_typespec()->Actual_typespec(), current_instance);
                            }
                            int w = 0;
                            if (rs && !rs->empty() && nonconst(rs)) {
                                if (rs->size() != 1 || ew <= 0) { ok = false; break; }
                                auto r0 = (*rs)[0];
                                RTLIL::Const l = r0->Left_expr() ? evaluate_single_operand(r0->Left_expr(), local_vars) : RTLIL::Const();
                                RTLIL::Const r = r0->Right_expr() ? evaluate_single_operand(r0->Right_expr(), local_vars) : RTLIL::Const();
                                if (l.size() == 0 || r.size() == 0 || !l.is_fully_def() || !r.is_fully_def()) { ok = false; break; }
                                long long li = const_as_int64(l), ri = const_as_int64(r);
                                long long n = std::abs(li - ri) + 1;
                                w = (int)(n * ew);
                            } else {
                                w = mt ? get_width_from_typespec(mt, current_instance) : 0;
                            }
                            if (w <= 0) { ok = false; break; }
                            fields.push_back({std::string(m->VpiName()), 0, w});
                        }
                        if (any_dep && !ok) {
                            log_warning("Unsupported record local '%s' constrained by the formals in "
                                        "compile-time evaluation\n", var_name.c_str());
                            feval_unsupported_ = true;
                        } else if (any_dep) {
                            int off = 0;
                            for (auto it = fields.rbegin(); it != fields.rend(); ++it) {
                                it->off = off;
                                off += it->width;
                            }
                            vhdl_record_local_layout_[var] = fields;
                            width = off;
                            local_vars[var_name] = RTLIL::Const(0, width);
                            local_declared_widths[var_name] = width;
                            uhdm_trace("    record local %s sized by the formals: %d bits\n",
                                var_name.c_str(), width);
                        }
                    }
            uhdm_trace("    Declared local variable %s in function scope (width=%d)\n",
                var_name.c_str(), width);
            if (auto v = dynamic_cast<const UHDM::variables*>(var)) {
                if (v->Expr()) {
                    // A VHDL `(others => (others => '1'))` fills the whole
                    // local with one bit; the evaluator has no target width
                    // for an aggregate and left it 0 (#2124).
                    RTLIL::State fill;
                    if (width > 0 && is_vhdl_source(v) && vhdl_others_fill(v->Expr(), fill)) {
                        local_vars[var_name] = RTLIL::Const(fill, width);
                    } else if (v->Expr()->UhdmType() == uhdmoperation &&
                               any_cast<const operation*>(v->Expr())->VpiOpType() == vpiAssignmentPatternOp) {
                        // Any other aggregate (`(others => iValue)` of a
                        // formal): against the local's type at the width it
                        // was declared with.  evaluate_single_operand has no
                        // aggregate and returned nothing, so the local stayed
                        // 0 (#2269, Vhdl2019Cob issue1460).
                        const typespec* vts = v->Typespec() ? v->Typespec()->Actual_typespec() : nullptr;
                        auto agg = any_cast<const operation*>(v->Expr());
                        RTLIL::Const init;
                        // `(others => x)` of an UNCONSTRAINED array type: the
                        // type gives the element, the declaration the count.
                        const UHDM::tagged_pattern* tp =
                            (agg->Operands() && agg->Operands()->size() == 1)
                                ? dynamic_cast<const UHDM::tagged_pattern*>((*agg->Operands())[0]) : nullptr;
                        auto at = dynamic_cast<const UHDM::array_typespec*>(vts);
                        if (tp && tp->Pattern() && tp->Typespec() &&
                            tp->Typespec()->VpiName() == "default" && at && at->Elem_typespec() && width > 0) {
                            int ew = get_width_from_typespec(at->Elem_typespec()->Actual_typespec(), current_instance);
                            RTLIL::Const x = evaluate_single_operand(tp->Pattern(), local_vars);
                            if (ew > 0 && width % ew == 0 && !x.empty()) {
                                RTLIL::SigSpec e(x);
                                if (e.size() < ew) e.extend_u0(ew, (x.flags & RTLIL::CONST_FLAG_SIGNED) != 0);
                                else e = e.extract(0, ew);
                                RTLIL::SigSpec all;
                                for (int k = 0; k < width / ew; k++) all.append(e);
                                init = all.as_const();
                            }
                        }
                        if (init.empty()) {
                            init = evaluate_pattern_const(agg, vts, local_vars, width);
                            // A POSITIONAL aggregate initialising an
                            // ASCENDING one-dimensional local (`variable v :
                            // c_array := (b, b + 1, ...)`, `c_array` 0 to 3)
                            // comes laid out first-on-top, as a declaration
                            // with no assignment to type it does; the
                            // evaluator keeps element i at (i - low) * ew,
                            // the left element at the LSB, as `v := (...)`
                            // stores it.  Unreversed, a returned v came out
                            // mirrored (#2407).
                            auto av1 = dynamic_cast<const UHDM::array_var*>(v);
                            bool positional = is_vhdl_source(v) && agg->Operands() && agg->Operands()->size() > 1;
                            if (positional)
                                for (auto o : *agg->Operands())
                                    if (!o || o->UhdmType() == uhdmtagged_pattern) positional = false;
                            if (positional && av1 && av1->Ranges() && av1->Ranges()->size() == 1 && !init.empty()) {
                                const UHDM::range* r0 = (*av1->Ranges())[0];
                                RTLIL::Const lc = r0->Left_expr() ? evaluate_single_operand(r0->Left_expr(), local_vars) : RTLIL::Const();
                                RTLIL::Const rc = r0->Right_expr() ? evaluate_single_operand(r0->Right_expr(), local_vars) : RTLIL::Const();
                                const int n = (int)agg->Operands()->size();
                                if (!lc.empty() && !rc.empty() && lc.is_fully_def() && rc.is_fully_def() &&
                                    const_as_int64(lc) < const_as_int64(rc) &&
                                    const_as_int64(rc) - const_as_int64(lc) + 1 == n && init.size() % n == 0) {
                                    const int ew = init.size() / n;
                                    RTLIL::Const rev = init;
                                    for (int k = 0; k < n; k++)
                                        for (int b = 0; b < ew; b++)
                                            rev.set((n - 1 - k) * ew + b, init[k * ew + b]);
                                    init = rev;
                                }
                            }
                        }
                        if (!init.empty())
                            local_vars[var_name] = init;
                    } else {
                        RTLIL::Const init = evaluate_single_operand(v->Expr(), local_vars);
                        if (!init.empty())
                            local_vars[var_name] = init;
                    }
                }
            }
        }
    }

    // Evaluate the function body
    if (func_def->Stmt()) {
        RTLIL::Const result = evaluate_function_stmt(func_def->Stmt(), local_vars, func_name);
        // The function might have modified its return value
        if (local_vars.count(func_name)) {
            result = local_vars[func_name];
        }
    }
    
    // Extract output parameters
    if (func_def->Io_decls()) {
        for (auto io : *func_def->Io_decls()) {
            if (io->VpiDirection() == vpiOutput) {
                std::string param_name = std::string(io->VpiName());
                if (local_vars.count(param_name)) {
                    output_params[param_name] = local_vars[param_name];
                    log("  Output parameter %s = %s\n", param_name.c_str(),
                        local_vars[param_name].as_string().c_str());
                }
            }
        }
    }
    
    // Return the function's result, clamped to the declared return width.
    // The body may assign a wider constant (e.g. 64-bit input -1 to a 32-bit
    // return variable), so we truncate to ret_width.  When the body assigns
    // a narrower value, sign-extend if EITHER the return type is signed OR
    // the body's last assignment came from a signed source (tracked via
    // CONST_FLAG_SIGNED propagated from input parameters).  This matches
    // SV's assignment-widening rule: a signed RHS sign-extends to fit a
    // wider LHS even when the LHS itself is unsigned.
    recursion_depth--;
    // The returned local's range is evaluated below, after this scope is
    // restored to the caller's: `variable tmp : tv(x'range)` reads the
    // FORMAL x's range, which lives only in this call's state.
    auto fn_vhdl_ranges = vhdl_local_ranges_;
    auto fn_vhdl_null = vhdl_local_null_;
    auto fn_decl_widths = local_declared_widths;
    array_local_element_widths = saved_array_widths;
    vhdl_local_ranges_ = saved_vhdl_ranges;
    vhdl_local_elem_ranges_ = saved_vhdl_elem_ranges;
    vhdl_local_null_ = saved_vhdl_null;
    array_local_unpacked_dims = saved_array_dims;
    array_local_unpacked_names = saved_array_names;
    array_local_1d_bounds = saved_array_1d;
    local_declared_widths = saved_decl_widths;
    if (local_vars.count(func_name)) {
        RTLIL::Const result = local_vars[func_name];
        if (ret_unconstrained && (int)result.size() > ret_width) ret_width = result.size();
        // ... and an unconstrained ARRAY of composite elements is exactly
        // as wide as the value returned: measured from the return
        // expression at its operands' widths (`int_vector'(a, b) & c` with
        // 64-bit formals), it took a fourth element (#2414).
        if (ret_unconstrained && is_vhdl_source(func_def) && result.size() > 0 && (int)result.size() < ret_width &&
            func_def->Return() && func_def->Return()->Typespec())
            if (auto rat = dynamic_cast<const UHDM::array_typespec*>(func_def->Return()->Typespec()->Actual_typespec());
                rat && rat->Elem_typespec() && rat->Elem_typespec()->Actual_typespec() &&
                !dynamic_cast<const UHDM::array_typespec*>(rat->Elem_typespec()->Actual_typespec())) {
                int ew = get_width_from_typespec(rat->Elem_typespec()->Actual_typespec(), current_instance);
                if (ew > 1 && result.size() % ew == 0) ret_width = result.size();
            }
        if ((int)result.size() != ret_width) {
            bool effective_signed = ret_signed
                || (result.flags & RTLIL::CONST_FLAG_SIGNED);
            RTLIL::SigSpec sig(result);
            if (sig.size() < ret_width)
                sig.extend_u0(ret_width, effective_signed);
            else
                sig = sig.extract(0, ret_width);
            result = sig.as_const();
            if (ret_signed) result.flags |= RTLIL::CONST_FLAG_SIGNED;
        }
        // The evaluator keeps an array local's element i at (i - low) * ew.
        // A value leaves the function in the reader's packing, where the
        // LEFT element is the most significant -- the same thing only for
        // a descending range.  A VHDL function returning `array (0 to 15)`
        // handed its elements over reversed: a RAM initialised from it read
        // word 15 - a at address a (#2124).  A call from inside another
        // folded body keeps the evaluator's layout.
        // An UNCONSTRAINED return type has no range: the direction is the
        // returned local's (`variable r : integer_vector(1 to n)`, #2269).
        const UHDM::array_typespec* ret_at = nullptr;
        if (func_def->Return() && func_def->Return()->Typespec())
            ret_at = dynamic_cast<const UHDM::array_typespec*>(func_def->Return()->Typespec()->Actual_typespec());
        if (ret_unconstrained && func_def->Variables()) {
            std::string returned;
            std::function<void(const UHDM::any*)> find_ret = [&](const UHDM::any* st) {
                if (!st || !returned.empty()) return;
                if (auto rs = dynamic_cast<const UHDM::return_stmt*>(st)) {
                    if (auto r = dynamic_cast<const UHDM::ref_obj*>(rs->VpiCondition())) returned = r->VpiName();
                    return;
                }
                if (auto b = dynamic_cast<const UHDM::begin*>(st); b && b->Stmts())
                    for (auto x : *b->Stmts()) find_ret(x);
            };
            find_ret(func_def->Stmt());
            for (auto var : *func_def->Variables())
                if (!returned.empty() && std::string_view(var->VpiName()) == returned)
                    if (auto ev = dynamic_cast<const UHDM::expr*>(var); ev && ev->Typespec())
                        if (auto lat = dynamic_cast<const UHDM::array_typespec*>(ev->Typespec()->Actual_typespec()))
                            ret_at = lat;
            if (!returned.empty())
                if (auto av = std::find_if(func_def->Variables()->begin(), func_def->Variables()->end(),
                        [&](const UHDM::variables* x) { return std::string_view(x->VpiName()) == returned; });
                    av != func_def->Variables()->end())
                    if (auto arr = dynamic_cast<const UHDM::array_var*>(*av); arr && arr->Ranges() && arr->Ranges()->size() == 1)
                        ret_ranges_override = arr->Ranges();
        }
        const UHDM::VectorOfrange* ret_ranges = ret_ranges_override ? ret_ranges_override
                                                : (ret_at ? ret_at->Ranges() : nullptr);
        if (!nested_call) {
            last_vhdl_array_result_n_ = 0;
            last_vhdl_array_result_desc_ = false;
            last_vhdl_array_result_range_ok_ = fn_return_dims_.size() == 1;
            if (last_vhdl_array_result_range_ok_) {
                last_vhdl_array_result_left_ = fn_return_dims_[0].low;
                last_vhdl_array_result_right_ = (int64_t)fn_return_dims_[0].low + fn_return_dims_[0].count - 1;
            }
            // An array result with no returned local to range it (`return
            // init & one;`): its element count from the element width.
            if (ret_unconstrained && is_vhdl_source(func_def) && func_def->Return() &&
                func_def->Return()->Typespec())
                if (auto rat = dynamic_cast<const UHDM::array_typespec*>(func_def->Return()->Typespec()->Actual_typespec());
                    rat && rat->Elem_typespec() && rat->Elem_typespec()->Actual_typespec()) {
                    int ew = get_width_from_typespec(rat->Elem_typespec()->Actual_typespec(), current_instance);
                    if (ew > 0 && result.size() % ew == 0 && result.size() / ew > 1)
                        last_vhdl_array_result_n_ = result.size() / ew;
                }
        }
        if (!nested_call) last_vhdl_array_result_dims_.clear();
        // The shape of a multi-dimensional result, for a generic of an
        // unconstrained type (#2171): the type's, else the returned
        // aggregate's.  It stays in the evaluator's layout here.
        // Only a MULTI-dimensional result: measuring a one-dimensional
        // local's range (`data_vector(0 to n-1)`) imported the formal `n`
        // into the caller's netlist (GhdlGna issue2592).
        auto multi_dim = [](const UHDM::array_typespec* at) {
            if (!at) return false;
            if (at->Ranges() && at->Ranges()->size() >= 2) return true;
            if (at->Index_typespecs() && at->Index_typespecs()->size() >= 2) return true;
            return at->Elem_typespec() &&
                   dynamic_cast<const UHDM::array_typespec*>(at->Elem_typespec()->Actual_typespec()) != nullptr;
        };
        if (!nested_call && is_vhdl_source(func_def) && ret_at &&
            (!fn_return_dims_.empty() || multi_dim(dynamic_cast<const UHDM::array_typespec*>(ret_at)))) {
            std::vector<VhdlDim> rd;
            const UHDM::typespec* leaf = nullptr;
            bool unc = false;
            if (!fn_return_dims_.empty())
                rd = fn_return_dims_;
            else if (!vhdl_array_dims(ret_at, nullptr, rd, leaf, unc))
                rd.clear();
            long long nel = 1;
            for (auto& d : rd) nel *= d.count;
            if (rd.size() >= 2 && nel > 0 && result.size() % nel == 0) {
                last_vhdl_array_result_dims_ = rd;
                // A returned aggregate is in the reader's layout already; a
                // returned local, in the evaluator's.
                last_vhdl_array_result_reader_layout_ = !fn_return_dims_.empty();
            }
        }
        if (!nested_call && is_vhdl_source(func_def) && ret_at)
            if (auto at = ret_at)
                if (ret_ranges && ret_ranges->size() == 1 &&
                    (*ret_ranges)[0]->Left_expr() && (*ret_ranges)[0]->Right_expr()) {
                    (void)at;
                    // Under the function's own formals' ranges: restored to
                    // the caller's, `tmp : tv(x'range)` of an ascending
                    // actual read x as `W-1 downto 0`, and the result of
                    // an array of one-bit elements kept its elements
                    // reversed (NvcRegress operator2 check_3).
                    std::swap(vhdl_local_ranges_, fn_vhdl_ranges);
                    std::swap(vhdl_local_null_, fn_vhdl_null);
                    std::swap(local_declared_widths, fn_decl_widths);
                    RTLIL::Const lc = evaluate_single_operand((*ret_ranges)[0]->Left_expr(), local_vars);
                    RTLIL::Const rc = evaluate_single_operand((*ret_ranges)[0]->Right_expr(), local_vars);
                    std::swap(vhdl_local_ranges_, fn_vhdl_ranges);
                    std::swap(vhdl_local_null_, fn_vhdl_null);
                    std::swap(local_declared_widths, fn_decl_widths);
                    if (lc.size() > 0 && rc.size() > 0 && lc.is_fully_def() && rc.is_fully_def()) {
                        int64_t l = const_as_int64(lc), r = const_as_int64(rc);
                        int64_t n = r - l + 1;
                        if (int64_t cnt = std::llabs(r - l) + 1; cnt > 1 && result.size() % cnt == 0) {
                            last_vhdl_array_result_n_ = (int)cnt;
                            last_vhdl_array_result_desc_ = l > r;
                        }
                        if (l < r && n > 1 && result.size() % n == 0) {
                            int ew = result.size() / (int)n;
                            RTLIL::Const rev = result;
                            for (int64_t k = 0; k < n; k++)
                                for (int b = 0; b < ew; b++)
                                    rev.set((n - 1 - k) * ew + b, result[k * ew + b]);
                            result = rev;
                        }
                    }
                }
        // An unconstrained ONE-dimensional aggregate result (`return (4 =>
        // 4, 3 => 3, 5 => 5)`, `return (3, 4, 5)`) is laid out as the reader
        // lays out an aggregate, the left element on top.  A call nested in
        // another folded body hands its value to the evaluator, which keeps
        // an array local with its LOWEST index low: turned there, `x :=
        // get_array` read x(1) = 5 (#2430).  `return get_array` hands the
        // turned value on, and the outermost call turns it back.
        feval_nested_result_dims_.clear();
        if (fn_return_dims_.size() == 1 && fn_return_dims_[0].count > 1 && fn_return_dims_[0].asc &&
            result.size() % fn_return_dims_[0].count == 0 && is_vhdl_source(func_def)) {
            if (nested_call) {
                if (!fn_return_eval_layout_) result = vhdl_flip_ascending_dims(result, fn_return_dims_);
                feval_nested_result_dims_ = fn_return_dims_;
            } else if (fn_return_eval_layout_) {
                result = vhdl_flip_ascending_dims(result, fn_return_dims_);
            }
        }
        log("  Function result = %s\n", result.as_string().c_str());
        return result;
    }

    array_local_element_widths = saved_array_widths;
    vhdl_local_ranges_ = saved_vhdl_ranges;
    vhdl_local_elem_ranges_ = saved_vhdl_elem_ranges;
    vhdl_local_null_ = saved_vhdl_null;
    array_local_unpacked_dims = saved_array_dims;
    array_local_unpacked_names = saved_array_names;
    array_local_1d_bounds = saved_array_1d;
    local_declared_widths = saved_decl_widths;
    return RTLIL::Const(0, 32);
}

bool UhdmImporter::flat_unpacked_index(const std::vector<std::pair<int,int>>& dims,
                                       const std::vector<int>& indices, int& flat) {
    if (dims.empty() || indices.size() != dims.size()) return false;
    flat = 0;
    for (size_t k = 0; k < dims.size(); k++) {
        int off = indices[k] - dims[k].second;
        if (off < 0 || off >= dims[k].first) return false;
        flat = flat * dims[k].first + off;
    }
    return true;
}

// Helper to evaluate statements during compile-time function evaluation
// Compile-time case item match honouring casez (`z`/`?` bits) and casex
// (`x`/`z` bits) wildcards in the ITEM; an exact `case` compares all bits.
static bool case_const_matches(const case_stmt* cs, const RTLIL::Const& sel, const RTLIL::Const& item) {
    int ct = cs ? cs->VpiCaseType() : vpiCaseExact;
    if (ct == vpiCaseMatching) ct = vpiCaseX;   // VHDL case?: '-' (x) matches all
    int w = std::max(sel.size(), item.size());
    for (int i = 0; i < w; i++) {
        RTLIL::State ib = i < item.size() ? item[i] : RTLIL::State::S0;
        RTLIL::State sb = i < sel.size() ? sel[i] : RTLIL::State::S0;
        if (ib == RTLIL::State::Sa) continue;
        if (ct == vpiCaseZ && ib == RTLIL::State::Sz) continue;
        if (ct == vpiCaseX && (ib == RTLIL::State::Sz || ib == RTLIL::State::Sx)) continue;
        if (ib != sb) return false;
    }
    return true;
}

// Declare one function-local variable for the compile-time evaluator and
// return its storage width.  Shared by block-scope declarations (`begin`
// Variables()) and FUNCTION-scope ones (`function::Variables()`, where a
// non-ANSI function's tf_item declarations land); until the latter went
// through here, `reg [63:0] tbl [0:3];` after an `input` declaration was
// never declared at all -- every `tbl[i]` was a one-bit write and an empty
// read.
int UhdmImporter::declare_function_local(const UHDM::any* var,
                                         std::map<std::string, RTLIL::Const>& scope_vars) {
    std::string var_name = std::string(var->VpiName());
    // For an unpacked array_var (e.g. `reg [3:0] state[4]`),
    // flatten the storage into a single wide Const where
    // element `i` occupies bits `[i*ew + ew - 1 : i*ew]`.
    // Bit-select / var-select access on the array is handled
    // below using the same offset arithmetic.
    int width = 0;
    if (var->UhdmType() == uhdmarray_var) {
        auto av = any_cast<const array_var*>(var);
        int elem_w = 1;
        if (av->Variables() && !av->Variables()->empty())
            elem_w = get_width(av->Variables()->at(0), current_instance);
        // Surelog stores the array's unpacked dimensions inside
        // its typespec (`array_typespec::Ranges()`), not on the
        // array_var directly.  Walk to the typespec.
        VectorOfrange* ranges = nullptr;
        if (av->Typespec()) {
            if (auto rt = av->Typespec()->Actual_typespec()) {
                if (rt->UhdmType() == uhdmarray_typespec) {
                    auto ats = any_cast<const array_typespec*>(rt);
                    ranges = ats->Ranges();
                    // A TYPEDEF'd unpacked array local
                    // (`typedef int unsigned perm_t [W];
                    // perm_t p;`) has no inner Variables():
                    // its element type is the typespec's
                    // Elem_typespec.  Left at 1 bit, the
                    // function's whole result packed one
                    // bit per element (common_cells
                    // cc_sub_per_hash get_permutations).
                    // (VHDL measures it below, over the call's values:
                    // measured here a formal in the element's range was a
                    // name the module does not have, and became a wire.)
                    if (!is_vhdl_source(var) && (!av->Variables() || av->Variables()->empty()) &&
                        ats->Elem_typespec() &&
                        ats->Elem_typespec()->Actual_typespec()) {
                        int ew = get_width_from_typespec(
                            ats->Elem_typespec()->Actual_typespec(),
                            current_instance);
                        if (ew > 1) elem_w = ew;
                    }
                    // A VHDL element type sized by this call's FORMALS
                    // (`type bit_vector_array is array (natural range <>) of
                    // bit_vector(dataw-1 downto 0)`, nvc issue94): only the
                    // call's values measure it.  Measured without them it was
                    // one bit per element, and an element write that did not
                    // fit gave up the fold (#2423).
                    if (is_vhdl_source(var) && ats->Elem_typespec() &&
                        ats->Elem_typespec()->Actual_typespec()) {
                        int ew = vhdl_eval_type_width(ats->Elem_typespec()->Actual_typespec(), scope_vars);
                        if (ew > 0 && ew != elem_w) {
                            uhdm_trace("    array_var %s: element %d bits by its type over the call's values (was %d)\n",
                                       var_name.c_str(), ew, elem_w);
                            elem_w = ew;
                        }
                    }
                }
            }
        }
        int total = 1;
        std::vector<std::pair<int,int>> udims;
        if (ranges) {
            for (auto r : *ranges) {
                if (r->Left_expr() && r->Right_expr()) {
                    RTLIL::Const lv = evaluate_single_operand(r->Left_expr(), scope_vars);
                    RTLIL::Const rv = evaluate_single_operand(r->Right_expr(), scope_vars);
                    int left = lv.size() > 0 ? lv.as_int() : 0;
                    int right = rv.size() > 0 ? rv.as_int() : 0;
                    // A VHDL range runs in its own direction: `ta(apple
                    // downto banana)` is NULL, not two elements (#2424).
                    int cnt = std::abs(left - right) + 1;
                    if (is_vhdl_source(var) && lv.size() > 0 && rv.size() > 0) {
                        int64_t ne = range_elems(r, left, right);
                        if (ne >= 0 && ne <= (1 << 24)) cnt = (int)ne;
                        if (ranges->size() == 1) {
                            vhdl_local_ranges_[var_name] = {left, right};
                            if (cnt == 0) vhdl_local_null_.insert(var_name);
                            else vhdl_local_null_.erase(var_name);
                        }
                    }
                    total *= cnt;
                    udims.push_back({cnt, std::min(left, right)});
                }
            }
        }
        width = total * elem_w;
        array_local_element_widths[var_name] = elem_w;
        // A MULTI-dim unpacked local (`int unsigned p [R][W]`,
        // common_cells cc_sub_per_hash's permutation tables):
        // `p[r][i]` is element (r*W + i), not bit i of
        // element r — record the dims for the select sites.
        if (udims.size() >= 2)
            array_local_unpacked_dims[var_name] = udims;
        else if (udims.size() == 1)
            array_local_1d_bounds[var_name] = {udims[0].second, udims[0].first};
        else
            array_local_1d_bounds.erase(var_name);
        uhdm_trace("    array_var %s: elem_w=%d, total=%d, width=%d\n",
            var_name.c_str(), elem_w, total, width);
    } else if (var->UhdmType() == uhdmpacked_array_var) {
        // Packed array of (e.g.) enums: `sp2v_e [1:0] out` — element
        // width comes from Elements()[0], total from get_width.  Register
        // the element width so `out[0] = X` writes a whole element slice
        // rather than a single bit.
        auto pav = any_cast<const packed_array_var*>(var);
        width = get_width(var, current_instance);
        int elem_w = 1;
        if (pav->Elements() && !pav->Elements()->empty())
            if (auto e0 = dynamic_cast<const UHDM::any*>((*pav->Elements())[0]))
                elem_w = get_width(e0, current_instance);
        if (elem_w > 0) array_local_element_widths[var_name] = elem_w;
        uhdm_trace("    packed_array_var %s: elem_w=%d, width=%d\n",
            var_name.c_str(), elem_w, width);
    } else {
        // A VHDL local whose range reads a FORMAL (numeric_std resize's
        // `result : UNSIGNED(new_size - 1 downto 0)`) is measured with the
        // call's own values.  get_width() resolves names against the
        // module, where `new_size` is unknown: it fabricated a wire and a
        // $sub cell in the module on every evaluation -- GhdlGna issue715
        // evaluates resize 16384 times for one RAM initialiser and ran out
        // of memory.
        width = 0;
        if (is_vhdl_source(var))
            if (auto v = dynamic_cast<const UHDM::variables*>(var))
                if (auto ats = v->Typespec() ? v->Typespec()->Actual_typespec() : nullptr) {
                    const UHDM::VectorOfrange* rgs = nullptr;
                    if (ats->UhdmType() == uhdmlogic_typespec &&
                        !any_cast<const UHDM::logic_typespec*>(ats)->Elem_typespec())
                        rgs = any_cast<const UHDM::logic_typespec*>(ats)->Ranges();
                    else if (ats->UhdmType() == uhdmbit_typespec)
                        rgs = any_cast<const UHDM::bit_typespec*>(ats)->Ranges();
                    if (rgs && rgs->size() == 1 && (*rgs)[0]->Left_expr() && (*rgs)[0]->Right_expr()) {
                        RTLIL::Const l = evaluate_single_operand((*rgs)[0]->Left_expr(), scope_vars);
                        RTLIL::Const r = evaluate_single_operand((*rgs)[0]->Right_expr(), scope_vars);
                        if (l.size() > 0 && r.size() > 0 && l.is_fully_def() && r.is_fully_def()) {
                            int64_t lv = const_as_int64(l), rv = const_as_int64(r);
                            int64_t n = range_elems((*rgs)[0], lv, rv);
                            if (n >= 0 && n <= (1 << 24)) {
                                width = (int)n;
                                vhdl_local_ranges_[var_name] = {lv, rv};
                                if (n == 0) vhdl_local_null_.insert(var_name);
                                else vhdl_local_null_.erase(var_name);
                            }
                        }
                    }
                }
        if (width == 0 && !vhdl_local_null_.count(var_name)) width = get_width(var, current_instance);
        // A packed multi-dimensional local (`logic [4:0][1:0]
        // result`, often via a typedef) needs its inner element
        // width registered so element / part-select access
        // (`result[i]`, `result[i][hi:lo]`) slices the right
        // bits in const-eval (BitSelectPartSelectInFunction).
        // `bit [N-1:0][15:0] list` is a bit_typespec, NOT a logic_typespec,
        // and this branch only looked at the latter -- so no element width
        // was registered, `list[i] = chunk` wrote ONE bit, and the local
        // became a bitmask of "chunk was nonzero".  rggen_or_reducer's
        // get_sub_n_list builds its reduction schedule exactly that way;
        // every `SUB_N_LIST[i] == 2` then compared 1 == 2, the reducer took
        // its ELSE arm with no OR at all, and rggen_mux dropped every entry
        // but the first (19 of 64 input vectors wrong; block_0 / block_1 /
        // uart_csr diverged with it).  It hid behind the default N = 1, where
        // the else arm IS the right one.  A bit_typespec carries Ranges() and
        // no Elem_typespec.
        if (auto v = dynamic_cast<const UHDM::variables*>(var)) {
            const UHDM::typespec* ats = (v->Typespec() ? v->Typespec()->Actual_typespec() : nullptr);
            const UHDM::VectorOfrange* rgs = nullptr;
            const UHDM::ref_typespec* elem = nullptr;
            if (ats && ats->UhdmType() == uhdmlogic_typespec) {
                auto lt = any_cast<const UHDM::logic_typespec*>(ats);
                rgs = lt->Ranges();
                elem = lt->Elem_typespec();
            } else if (ats && ats->UhdmType() == uhdmbit_typespec) {
                rgs = any_cast<const UHDM::bit_typespec*>(ats)->Ranges();
            }
            if (ats && (rgs || elem)) {
                int inner_w = 0;
                if (rgs && rgs->size() >= 2) {
                    auto ri = rgs->at(rgs->size() - 1);
                    if (ri->Left_expr() && ri->Right_expr()) {
                        int l = evaluate_single_operand(ri->Left_expr(), scope_vars).as_int();
                        int r = evaluate_single_operand(ri->Right_expr(), scope_vars).as_int();
                        inner_w = std::abs(l - r) + 1;
                    }
                } else if (elem && elem->Actual_typespec()) {
                    inner_w = get_width_from_typespec(elem->Actual_typespec(), current_instance);
                }
                if (inner_w > 1 && inner_w < width)
                    array_local_element_widths[var_name] = inner_w;
            } else {
            }
        } else {
        }
    }
    if (var->UhdmType() == uhdmarray_var)
        array_local_unpacked_names.insert(var_name);
    return width;
}

// An AGGREGATE in a body folded at compile time (`return (x => (5, 6), y =>
// 7);`, `r := (others => '1');`): the evaluator has no layout for it, and
// returned 0 (#2206).  Import it as a constant expression against its
// target's type, with the function's locals as the input mapping.  Empty
// when the type is unknown or the value does not fold.
bool UhdmImporter::vhdl_array_dims(const typespec* ts, const operation* agg,
                                   std::vector<VhdlDim>& dims, const typespec*& leaf,
                                   bool& unconstrained) {
    dims.clear();
    unconstrained = false;
    leaf = nullptr;
    const any* level = agg;       // the aggregate at the current depth
    for (const typespec* cur = ts; cur; ) {
        auto at = dynamic_cast<const array_typespec*>(cur);
        if (!at) { leaf = cur; break; }
        if (at->Ranges() && !at->Ranges()->empty()) {
            for (auto rg : *at->Ranges()) {
                RTLIL::SigSpec l = import_expression(rg->Left_expr());
                RTLIL::SigSpec r = import_expression(rg->Right_expr());
                if (!l.is_fully_const() || !r.is_fully_const() || l.empty() || r.empty()) return false;
                int li = l.as_const().as_int(true), ri = r.as_const().as_int(true);
                dims.push_back({std::abs(li - ri) + 1, li <= ri, std::min(li, ri)});
                auto lop = dynamic_cast<const operation*>(level);
                level = (lop && lop->VpiOpType() == vpiAssignmentPatternOp && lop->Operands() &&
                         !lop->Operands()->empty()) ? (*lop->Operands())[0] : nullptr;
            }
        } else {
            // `array (natural range <>, natural range <>) of ...`: one index
            // subtype per dimension; a positional aggregate's index range
            // starts at the subtype's left bound and runs ascending.
            unconstrained = true;
            if (!at->Index_typespecs() || at->Index_typespecs()->empty()) return false;
            for (auto irt : *at->Index_typespecs()) {
                const typespec* its = irt ? irt->Actual_typespec() : nullptr;
                int left = 0;
                bool known = false;
                if (auto it = dynamic_cast<const int_typespec*>(its)) {
                    if (it->Ranges() && !it->Ranges()->empty()) {
                        RTLIL::SigSpec l = import_expression((*it->Ranges())[0]->Left_expr());
                        RTLIL::SigSpec r = import_expression((*it->Ranges())[0]->Right_expr());
                        if (l.is_fully_const() && r.is_fully_const() && !l.empty() && !r.empty() &&
                            l.as_const().as_int(true) <= r.as_const().as_int(true)) {
                            left = l.as_const().as_int(true);
                            known = true;
                        }
                    } else if (its->VpiName() == "natural") {
                        left = 0; known = true;
                    } else if (its->VpiName() == "positive") {
                        left = 1; known = true;
                    }
                }
                if (!known) return false;
                auto lop = dynamic_cast<const operation*>(level);
                if (!lop || lop->VpiOpType() != vpiAssignmentPatternOp || !lop->Operands() ||
                    lop->Operands()->empty())
                    return false;
                for (auto o : *lop->Operands())
                    if (o->UhdmType() == uhdmtagged_pattern) return false;   // named / others
                dims.push_back({(int)lop->Operands()->size(), true, left});
                level = (*lop->Operands())[0];
            }
        }
        cur = at->Elem_typespec() ? at->Elem_typespec()->Actual_typespec() : nullptr;
    }
    return !dims.empty() && leaf;
}

bool UhdmImporter::vhdl_positional_aggregate(const operation* agg, const std::vector<VhdlDim>& dims,
                                             size_t d, int leaf_w,
                                             const std::map<std::string, RTLIL::Const>& local_vars,
                                             RTLIL::SigSpec& out) {
    if (!agg || agg->VpiOpType() != vpiAssignmentPatternOp || !agg->Operands() ||
        (int)agg->Operands()->size() != dims[d].count)
        return false;
    RTLIL::SigSpec res;
    for (auto it = agg->Operands()->rbegin(); it != agg->Operands()->rend(); ++it) {
        const any* o = *it;
        if (o->UhdmType() == uhdmtagged_pattern) return false;
        RTLIL::SigSpec part;
        if (d + 1 < dims.size()) {
            if (!vhdl_positional_aggregate(dynamic_cast<const operation*>(o), dims, d + 1, leaf_w,
                                           local_vars, part))
                return false;
        } else {
            RTLIL::Const c = o->VpiType() == vpiOperation
                ? evaluate_operation_const(any_cast<const operation*>(o), local_vars)
                : evaluate_single_operand(o, local_vars);
            if (c.empty() || !c.is_fully_def()) return false;
            part = RTLIL::SigSpec(c);
            if (part.size() < leaf_w) part.extend_u0(leaf_w, (c.flags & RTLIL::CONST_FLAG_SIGNED) != 0);
            else part = part.extract(0, leaf_w);
        }
        res.append(part);   // the later operands below, the first on top
    }
    out = res;
    return true;
}

RTLIL::Const UhdmImporter::vhdl_flip_ascending_dims(const RTLIL::Const& v, const std::vector<VhdlDim>& dims) {
    long long nel = 1;
    for (auto& d : dims) nel *= d.count;
    if (dims.empty() || nel <= 0 || v.size() % nel != 0) return v;
    int ew = v.size() / (int)nel;
    RTLIL::Const out = v;
    std::vector<int> off(dims.size(), 0);
    for (long long f = 0; f < nel; f++) {
        long long rem = f;
        for (int k = (int)dims.size() - 1; k >= 0; k--) {
            off[k] = (int)(rem % dims[k].count);
            rem /= dims[k].count;
        }
        long long pos = 0;
        for (size_t k = 0; k < dims.size(); k++)
            pos = pos * dims[k].count + (dims[k].asc ? dims[k].count - 1 - off[k] : off[k]);
        for (int b = 0; b < ew; b++)
            out.set(pos * ew + b, v[f * ew + b]);
    }
    return out;
}

// #2420: a VHDL condition that is not fully defined -- a local read before
// it is assigned holds 'U' (an X here), and `'U' /= '0'` is TRUE in VHDL
// where X reads as neither.  Taking a branch on it gave a defined, wrong
// result; the fold gives up instead.
bool UhdmImporter::vhdl_undef_condition(const any* stmt, const RTLIL::Const& cond) {
    if (!stmt || !is_vhdl_source(stmt) || cond.size() == 0 || cond.is_fully_def()) return false;
    if (!feval_unsupported_)
        log_warning("compile-time evaluation: a VHDL condition at line %d is not defined "
                    "(a local read before it is assigned?) (#2420)\n", stmt->VpiLineNo());
    feval_unsupported_ = true;
    return true;
}

// #2420: the width of a VHDL type whose ranges may depend on the call's
// formals (`bit_vector(dataw - 1 downto 0)`), evaluated against
// `local_vars`; 0 when it cannot be known.
int UhdmImporter::vhdl_eval_type_width(const typespec* ts, const std::map<std::string, RTLIL::Const>& local_vars) {
    if (!ts) return 0;
    auto count = [&](const VectorOfrange* rs) -> long long {
        long long n = 1;
        for (auto rg : *rs) {
            RTLIL::Const l = rg->Left_expr() ? evaluate_single_operand(rg->Left_expr(), local_vars) : RTLIL::Const();
            RTLIL::Const r = rg->Right_expr() ? evaluate_single_operand(rg->Right_expr(), local_vars) : RTLIL::Const();
            if (l.empty() || r.empty() || !l.is_fully_def() || !r.is_fully_def()) return 0;
            long long li = l.size() >= 32 ? const_as_int64(l) : l.as_int(true);
            long long ri = r.size() >= 32 ? const_as_int64(r) : r.as_int(true);
            n *= (li > ri ? li - ri : ri - li) + 1;
        }
        return n;
    };
    if (auto at = dynamic_cast<const array_typespec*>(ts)) {
        if (!at->Ranges() || at->Ranges()->empty() || !at->Elem_typespec()) return 0;
        long long n = count(at->Ranges());
        int ew = vhdl_eval_type_width(at->Elem_typespec()->Actual_typespec(), local_vars);
        return n > 0 && ew > 0 && n * ew <= INT_MAX ? (int)(n * ew) : 0;
    }
    if (auto lt = dynamic_cast<const logic_typespec*>(ts); lt && lt->Ranges() && !lt->Ranges()->empty())
        return (int)count(lt->Ranges());
    if (auto bt = dynamic_cast<const bit_typespec*>(ts); bt && bt->Ranges() && !bt->Ranges()->empty())
        return (int)count(bt->Ranges());
    return get_width_from_typespec(ts, current_instance);
}

// #2420: a VHDL aggregate of a (nested) array type, evaluated natively in
// a compile-time evaluation: positional elements, index choices (an
// integer or an enumeration literal) and `others`, at any depth, laid out
// as the reader lays out an aggregate (the left element on top).  The
// type's ranges may depend on the call's formals (`res : std_logic_vector
// (len - 1 downto 0)`), so they are evaluated against `local_vars`.
// Returns an empty Const for anything else (a range choice, an
// unconstrained level, a value that is not constant).
RTLIL::Const UhdmImporter::vhdl_eval_array_aggregate(const operation* agg, const typespec* ts,
                                                     const std::map<std::string, RTLIL::Const>& local_vars,
                                                     int width) {
    if (!agg || agg->VpiOpType() != vpiAssignmentPatternOp || !ts || !is_vhdl_source(agg)) return RTLIL::Const();
    struct Level { int count; bool asc; int64_t left; std::vector<std::string> names; bool low_at_lsb = false; };
    std::vector<Level> levels;
    const typespec* leaf = nullptr;
    bool unconstrained_top = false;
    bool string_leaf = false;
    auto eval_bound = [&](const expr* e, int64_t& v) -> bool {
        if (!e) return false;
        RTLIL::Const c = e->VpiType() == vpiOperation
                             ? evaluate_operation_const(any_cast<const operation*>(e), local_vars)
                             : evaluate_single_operand(e, local_vars);
        if (c.empty() || !c.is_fully_def()) {
            RTLIL::SigSpec sv = import_expression(e);
            if (!sv.is_fully_const() || sv.empty()) return false;
            c = sv.as_const();
        }
        v = c.size() >= 32 ? const_as_int64(c) : (int64_t)c.as_int(true);
        return true;
    };
    auto add_ranges = [&](const VectorOfrange* rs) -> bool {
        for (auto rg : *rs) {
            int64_t l, r;
            if (!eval_bound(rg->Left_expr(), l) || !eval_bound(rg->Right_expr(), r)) return false;
            int64_t n = (l > r ? l - r : r - l) + 1;
            if (n <= 0 || n > (1 << 20)) return false;
            levels.push_back({(int)n, l <= r, l, {}});
        }
        return true;
    };
    auto from_choices = [&]() -> bool {
        if (!agg->Operands() || agg->Operands()->empty()) return false;
                // An UNCONSTRAINED top level (`return (4 => 4, 3 => 3, 5 => 5)`
                // of `array (integer range <>) of integer`, `return (31 downto 0
                // => '1')`, which Surelog expands to one choice per index): a
                // named aggregate takes its bounds from its choices, and its
                // direction from the index subtype -- ascending (LRM 9.3.3.3).
                int64_t lo = INT64_MAX, hi = INT64_MIN;
                for (auto o : *agg->Operands()) {
                    auto tp = dynamic_cast<const tagged_pattern*>(o);
                    if (!tp) return false;
                    std::string nm(tp->VpiName());
                    char* endp = nullptr;
                    long long k = nm.empty() ? 0 : std::strtoll(nm.c_str(), &endp, 10);
                    if (nm.empty() || !endp || *endp) return false;
                    lo = std::min<int64_t>(lo, k);
                    hi = std::max<int64_t>(hi, k);
                }
                if (hi - lo + 1 <= 0 || hi - lo + 1 > (1 << 20)) return false;
                levels.push_back({(int)(hi - lo + 1), true, lo, {}});
                unconstrained_top = true;
                return true;
    };
    for (const typespec* cur = ts; cur;) {
        if (auto at = dynamic_cast<const array_typespec*>(cur)) {
            if (at->Ranges() && !at->Ranges()->empty()) {
                const size_t first = levels.size();
                if (!add_ranges(at->Ranges())) return RTLIL::Const();
                // A constrained array level is stored as the evaluator stores
                // an array local: its LOWEST index in the low slot
                // (array_local_slot), whatever the direction.
                for (size_t k = first; k < levels.size(); k++) levels[k].low_at_lsb = true;
            } else if (at->Index_typespecs() && at->Index_typespecs()->size() == 1 && levels.empty() &&
                       width <= 0 &&
                       !dynamic_cast<const enum_typespec*>((*at->Index_typespecs())[0]
                                                               ? (*at->Index_typespecs())[0]->Actual_typespec()
                                                               : nullptr)) {
                if (!from_choices()) return RTLIL::Const();
            } else if (at->Index_typespecs() && !at->Index_typespecs()->empty()) {
                for (auto irt : *at->Index_typespecs()) {
                    auto et = dynamic_cast<const enum_typespec*>(irt ? irt->Actual_typespec() : nullptr);
                    if (!et || !et->Enum_consts() || et->Enum_consts()->empty()) return RTLIL::Const();
                    Level lv{(int)et->Enum_consts()->size(), true, 0, {}};
                    lv.low_at_lsb = true;
                    for (auto ec : *et->Enum_consts()) lv.names.push_back(std::string(ec->VpiName()));
                    levels.push_back(lv);
                }
            } else {
                return RTLIL::Const();
            }
            cur = at->Elem_typespec() ? at->Elem_typespec()->Actual_typespec() : nullptr;
            continue;
        }
        if (auto lt = dynamic_cast<const logic_typespec*>(cur); lt && lt->Ranges() && !lt->Ranges()->empty()) {
            if (!add_ranges(lt->Ranges())) return RTLIL::Const();
            leaf = nullptr;   // one bit per element
            break;
        }
        if (auto bt = dynamic_cast<const bit_typespec*>(cur); bt && bt->Ranges() && !bt->Ranges()->empty()) {
            if (!add_ranges(bt->Ranges())) return RTLIL::Const();
            leaf = nullptr;
            break;
        }
        // A STRING at the top: characters of 8 bits, the left one on top,
        // as a string literal is laid out.  Its bounds come from the
        // choices, or from its positional count (index subtype positive).
        if (dynamic_cast<const string_typespec*>(cur) && levels.empty()) {
            if (width > 0) {
                if (width % 8) return RTLIL::Const();
                levels.push_back({width / 8, true, 1, {}});
            } else if (agg->Operands() && !agg->Operands()->empty() &&
                       !dynamic_cast<const tagged_pattern*>((*agg->Operands())[0])) {
                levels.push_back({(int)agg->Operands()->size(), true, 1, {}});
                unconstrained_top = true;
            } else if (!from_choices()) {
                return RTLIL::Const();
            }
            leaf = nullptr;
            string_leaf = true;
            break;
        }
        // An unconstrained bit_vector / std_logic_vector at the top.
        if ((dynamic_cast<const bit_typespec*>(cur) || dynamic_cast<const logic_typespec*>(cur)) &&
            levels.empty() && width <= 0) {
            if (!from_choices()) return RTLIL::Const();
            leaf = nullptr;
            break;
        }
        leaf = cur;
        break;
    }
    if (levels.empty()) return RTLIL::Const();
    // An UNCONSTRAINED element type (`array (natural range <>) of
    // bit_vector`, constrained only by the object's subtype `mat(0 to
    // 1)(7 downto 0)`): its type measures one bit, and the elements were cut
    // to it (vhdl_const_agg_layout_elem's m1).  Not laid out here.
    if (leaf && is_unconstrained_vector_ts(leaf)) return RTLIL::Const();
    if (auto lat = dynamic_cast<const array_typespec*>(leaf); lat && (!lat->Ranges() || lat->Ranges()->empty()))
        return RTLIL::Const();
    int leaf_w = leaf ? get_width_from_typespec(leaf, current_instance) : (string_leaf ? 8 : 1);
    if (leaf_w <= 0) return RTLIL::Const();
    long long total = leaf_w;
    for (auto& lv : levels) total *= lv.count;
    if (total <= 0 || total > (1 << 24) || (width > 0 && total != width)) return RTLIL::Const();
    const bool leaf_signed = leaf && (is_typespec_signed(leaf) || is_vhdl_integer_ts(leaf));
    auto lc = [](std::string v) {
        for (auto& ch : v) ch = (char)std::tolower((unsigned char)ch);
        return v;
    };
    // The position (0 = the left element) a choice names at level `d`.
    auto choice_pos = [&](const tagged_pattern* tp, size_t d, int& pos) -> bool {
        std::string nm(tp->VpiName());
        const Level& lv = levels[d];
        if (!lv.names.empty()) {
            for (int i = 0; i < (int)lv.names.size(); i++)
                if (lc(lv.names[i]) == lc(nm)) { pos = i; return true; }
            return false;
        }
        if (nm.empty()) return false;
        char* endp = nullptr;
        long long k = std::strtoll(nm.c_str(), &endp, 10);
        if (!endp || *endp) return false;
        long long p = lv.asc ? k - lv.left : lv.left - k;
        if (p < 0 || p >= lv.count) return false;
        pos = (int)p;
        return true;
    };
    auto is_others = [](const tagged_pattern* tp) {
        if (!tp->Typespec()) return false;
        std::string tn(tp->Typespec()->VpiName());
        if (tn.empty() && tp->Typespec()->Actual_typespec()) tn = std::string(tp->Typespec()->Actual_typespec()->VpiName());
        return tn == "default" || tn == "others";
    };
    std::function<bool(const any*, size_t, RTLIL::SigSpec&)> eval_level;
    auto eval_elem = [&](const any* e, size_t d, RTLIL::SigSpec& out) -> bool {
        if (d + 1 < levels.size()) return eval_level(e, d + 1, out);
        RTLIL::Const c;
        if (auto o = dynamic_cast<const operation*>(e); o && o->VpiOpType() == vpiAssignmentPatternOp) {
            if (!leaf) return false;
            c = evaluate_pattern_const(o, leaf, local_vars, leaf_w);
        } else {
            c = e->VpiType() == vpiOperation ? evaluate_operation_const(any_cast<const operation*>(e), local_vars)
                                             : evaluate_single_operand(e, local_vars);
        }
        if (c.empty() || !c.is_fully_def()) return false;
        // A vector's or string's element is one bit or one character: a
        // wider value is a SLICE (`("1010", "101010101010", others => '0')`
        // of a bit_vector, VHDL-2008), which this layout does not place.
        // Cut to one bit, the aggregate read 0 (GhdlGna issue1704).
        if (!leaf && c.size() > leaf_w) return false;
        out = RTLIL::SigSpec(c);
        if (out.size() < leaf_w) out.extend_u0(leaf_w, leaf_signed || (c.flags & RTLIL::CONST_FLAG_SIGNED) != 0);
        else out = out.extract(0, leaf_w);
        return true;
    };
    eval_level = [&](const any* e, size_t d, RTLIL::SigSpec& out) -> bool {
        auto a = dynamic_cast<const operation*>(e);
        if (!a || a->VpiOpType() != vpiAssignmentPatternOp || !a->Operands()) return false;
        const int n = levels[d].count;
        std::vector<RTLIL::SigSpec> slot(n);
        std::vector<bool> set(n, false);
        const any* others = nullptr;
        int pos = 0;
        for (auto o : *a->Operands()) {
            if (auto tp = dynamic_cast<const tagged_pattern*>(o)) {
                if (!tp->Pattern()) return false;
                if (is_others(tp)) { others = tp->Pattern(); continue; }
                int p;
                if (!choice_pos(tp, d, p)) return false;
                if (!eval_elem(tp->Pattern(), d, slot[p])) return false;
                set[p] = true;
            } else {
                if (pos >= n) return false;
                if (!eval_elem(o, d, slot[pos])) return false;
                set[pos++] = true;
            }
        }
        RTLIL::SigSpec fill;
        for (int i = 0; i < n; i++)
            if (!set[i]) {
                if (!others) return false;
                if (fill.empty() && !eval_elem(others, d, fill)) return false;
                slot[i] = fill;
            }
        out = RTLIL::SigSpec();
        if (levels[d].low_at_lsb) {
            // the lowest index first (at the low end): position 0 is the left one
            for (int i = 0; i < n; i++) out.append(slot[levels[d].asc ? i : n - 1 - i]);
        } else {
            for (int i = n - 1; i >= 0; i--) out.append(slot[i]);   // the left element on top
        }
        return true;
    };
    RTLIL::SigSpec res;
    if (!eval_level(agg, 0, res) || !res.is_fully_const() || res.size() != total) return RTLIL::Const();
    if (unconstrained_top && levels.size() == 1 && levels[0].left >= INT_MIN && levels[0].left <= INT_MAX)
        last_pattern_dims_ = {{levels[0].count, true, (int)levels[0].left}};
    return res.as_const();
}

RTLIL::Const UhdmImporter::evaluate_pattern_const(const operation* op, const typespec* ts,
                                                  const std::map<std::string, RTLIL::Const>& local_vars,
                                                  int width) {
    if (!op || op->VpiOpType() != vpiAssignmentPatternOp || !ts) return RTLIL::Const();
    last_pattern_dims_.clear();
    // A VHDL aggregate of an UNCONSTRAINED multi-dimensional array type
    // measures nothing from its type: its shape is the aggregate's
    // (`return ((1, 2, 3), (4, 5, 6))` of `array (natural range <>,
    // natural range <>) of integer` kept one element per row, #2171).
    // Laid out as the reader lays out an aggregate, the left element of
    // each dimension on top; last_pattern_dims_ carries the shape.
    if (is_vhdl_source(op) && dynamic_cast<const array_typespec*>(ts)) {
        std::vector<VhdlDim> dims;
        const typespec* leaf = nullptr;
        bool unc = false;
        if (vhdl_array_dims(ts, op, dims, leaf, unc) && unc && dims.size() >= 2) {
            int leaf_w = get_width_from_typespec(leaf, current_instance);
            RTLIL::SigSpec mod;
            if (leaf_w > 0 && vhdl_positional_aggregate(op, dims, 0, leaf_w, local_vars, mod) &&
                mod.is_fully_const()) {
                last_pattern_dims_ = dims;
                return mod.as_const();
            }
            return RTLIL::Const();
        }
    }
    // ... and of an unconstrained ONE-dimensional array type (`return (1, 2,
    // 3)` of `array (integer range <>) of integer`): as many elements as the
    // aggregate, the left one on top.  Measured by its type it was one
    // element, the fold failed and the call was X (#2196).  Positional
    // only; the layout does not need the index range (integer'left based).
    if (width <= 0 && is_vhdl_source(op) && op->Operands() && !op->Operands()->empty())
        if (auto at = dynamic_cast<const array_typespec*>(ts);
            at && (!at->Ranges() || at->Ranges()->empty()) && at->Elem_typespec() &&
            at->Elem_typespec()->Actual_typespec() &&
            !dynamic_cast<const array_typespec*>(at->Elem_typespec()->Actual_typespec())) {
            const typespec* ets = at->Elem_typespec()->Actual_typespec();
            int ew = get_width_from_typespec(ets, current_instance);
            bool esg = is_typespec_signed(ets) || is_vhdl_integer_ts(ets);
            RTLIL::SigSpec res;
            bool ok = ew > 0;
            for (auto it = op->Operands()->rbegin(); ok && it != op->Operands()->rend(); ++it) {
                const any* o = *it;
                if (o->UhdmType() == uhdmtagged_pattern) { ok = false; break; }
                RTLIL::Const c = o->VpiType() == vpiOperation
                                     ? evaluate_operation_const(any_cast<const operation*>(o), local_vars)
                                     : evaluate_single_operand(o, local_vars);
                if (c.empty() || !c.is_fully_def()) { ok = false; break; }
                RTLIL::SigSpec part(c);
                if (part.size() < ew) part.extend_u0(ew, esg); else part = part.extract(0, ew);
                res.append(part);   // the later operands below, the first on top
            }
            if (ok && res.is_fully_const()) {
                // Its index range: the index subtype's left bound, ascending.
                int64_t left = 0;
                bool known = false;
                if (at->Index_typespecs() && at->Index_typespecs()->size() == 1)
                    if (auto its = (*at->Index_typespecs())[0] ? (*at->Index_typespecs())[0]->Actual_typespec() : nullptr) {
                        if (its->VpiName() == "natural") { left = 0; known = true; }
                        else if (its->VpiName() == "positive") { left = 1; known = true; }
                        else if (auto it = dynamic_cast<const int_typespec*>(its);
                                 it && it->Ranges() && it->Ranges()->size() == 1) {
                            RTLIL::SigSpec l = import_expression((*it->Ranges())[0]->Left_expr());
                            if (l.is_fully_const() && !l.empty()) { left = const_as_int64(l.as_const()); known = true; }
                        }
                    }
                const int n = (int)op->Operands()->size();
                if (known && left >= INT_MIN && left + n - 1 <= INT_MAX)
                    last_pattern_dims_ = {{n, true, (int)left}};
                return res.as_const();
            }
        }
    // `width`: the target's width when the caller measured it already -- a
    // local `ArrayType(1 to Size)` is sized by a FORMAL, which the typespec
    // cannot be measured against outside the call (#2269).
    int w = width > 0 ? width : get_width_from_typespec(ts, current_instance);
    if (w <= 0) return is_vhdl_source(op) ? vhdl_eval_array_aggregate(op, ts, local_vars, width) : RTLIL::Const();
    std::map<std::string, RTLIL::SigSpec> mapping;
    for (auto& kv : local_vars) mapping[kv.first] = RTLIL::SigSpec(kv.second);
    const typespec* saved_ts = expression_context_typespec;
    int saved_w = expression_context_width;
    bool saved_fold = force_const_fold;
    expression_context_typespec = ts;
    expression_context_width = w;
    force_const_fold = true;
    // A VHDL element type sized by the call's formals (`bit_vector(dataw - 1
    // downto 0)`) is measured inside the import, which reads names through
    // the parameter frames, not `mapping`: unbound there, `dataw` became a
    // 1-bit module wire.
    const bool bind_frame = is_vhdl_source(op);
    if (bind_frame) func_param_binds_.push_back(mapping);
    RTLIL::SigSpec v = import_expression(op, &mapping);
    if (bind_frame) func_param_binds_.pop_back();
    expression_context_typespec = saved_ts;
    expression_context_width = saved_w;
    force_const_fold = saved_fold;
    // A VHDL record with an UNCONSTRAINED element (`x : integer_vector`)
    // measures one element of it; the aggregate's own elements size it
    // (`return (x => (5, 6));`, #2343).
    bool unc_record = false;
    if (auto rst = dynamic_cast<const struct_typespec*>(ts); rst && rst->Members() && is_vhdl_source(op))
        for (auto m : *rst->Members())
            if (auto a2 = m->Typespec() ? dynamic_cast<const array_typespec*>(m->Typespec()->Actual_typespec()) : nullptr)
                unc_record |= !a2->Ranges() || a2->Ranges()->empty();
    if (!v.is_fully_const() || (v.size() != w && !(unc_record && v.size() > w))) {
        if (is_vhdl_source(op)) return vhdl_eval_array_aggregate(op, ts, local_vars, width);
        return RTLIL::Const();
    }
    return v.as_const();
}

RTLIL::Const UhdmImporter::evaluate_function_stmt(const UHDM::any* stmt,
                                                  std::map<std::string, RTLIL::Const>& local_vars,
                                                  const std::string& func_name) {
    if (!stmt) return RTLIL::Const();
    // After a `return`, nothing else of the body runs: `for i in s'range loop
    // if s(i) = c then return true; end if; end loop; return false;` kept
    // looping and the trailing `return false` overwrote the result (#2278).
    if (func_returned_) return RTLIL::Const();
    if (feval_over_budget_ || ++feval_steps_ > kFevalStepBudget) {
        feval_over_budget_ = true;
        func_loop_break_ = true;     // unwind every enclosing loop
        return RTLIL::Const();
    }

    int stmt_type = stmt->VpiType();

    // A bare `i++` / `i--` statement (typically a for-loop's inc): Surelog
    // emits an operation node, not an assignment.  Without this the inc
    // silently no-oped and the compile-time for-loop above never advanced —
    // fpnew_pkg's min/max_fp_width spun to the iteration limit and every
    // dependent width folded to 0.
    if (stmt_type == vpiOperation) {
        auto op = any_cast<const operation*>(stmt);
        int ot = op ? op->VpiOpType() : 0;
        if ((ot == vpiPostIncOp || ot == vpiPreIncOp ||
             ot == vpiPostDecOp || ot == vpiPreDecOp) &&
            op->Operands() && op->Operands()->size() == 1) {
            std::string vn = std::string((*op->Operands())[0]->VpiName());
            auto it = local_vars.find(vn);
            if (it != local_vars.end()) {
                int delta = (ot == vpiPostIncOp || ot == vpiPreIncOp) ? 1 : -1;
                RTLIL::Const nv(it->second.as_int() + delta, it->second.size());
                it->second = nv;
                return nv;
            }
        }
    }

    switch (stmt_type) {
        case vpiParamAssign: {
            // Block-scoped `localparam` (e.g. `localparam other_mult = 2;`
            // inside `begin : op_j`).  Surelog emits these as
            // statements with the param's LHS + RHS, so evaluate the
            // RHS at compile time and stash it in `local_vars` so any
            // subsequent reference resolves to the constant value.
            const param_assign* pa = any_cast<const param_assign*>(stmt);
            if (pa && pa->Lhs() && pa->Rhs()) {
                std::string pname = std::string(pa->Lhs()->VpiName());
                if (!pname.empty()) {
                    RTLIL::Const pval =
                        evaluate_single_operand(pa->Rhs(), local_vars);
                    local_vars[pname] = pval;
                    uhdm_trace("    Declared local param %s = %s\n",
                        pname.c_str(),
                        pval.size() <= 32 ? std::to_string(pval.as_int()).c_str() : "<wide>");
                }
            }
            return RTLIL::Const();
        }
        case vpiAssignment: {
            const assignment* assign = any_cast<const assignment*>(stmt);

            // Get LHS info
            std::string lhs_name;
            bool is_bit_select = false;
            int bit_index = 0;
            // Array-aware LHS info: when the bit_select / var_select target is
            // an unpacked array_var (e.g. function-local `reg [3:0] state[4]`),
            // we splice element_width bits at element_offset rather than
            // single-bit assignment.
            bool lhs_is_array_element = false;
            int lhs_array_offset = 0;
            int lhs_array_element_width = 0;
            bool lhs_is_array_bit = false;
            int lhs_array_bit_offset = 0;
            // `result[i][hi:lo] = ...` on a packed multi-dim local: splice a
            // RANGE of bits starting at lhs_range_offset.
            bool lhs_is_range = false;
            bool lhs_elem_slice = false;  // a slice of one element of an array local
            const typespec* lhs_field_ts = nullptr;   // a whole record FIELD target's type (#2338)
            int lhs_range_offset = 0;
            int lhs_range_width = 0;

            if (assign->Lhs()) {
                int lhs_type = assign->Lhs()->VpiType();
                if (lhs_type == vpiRefObj ||
                    lhs_type == vpiRefVar) {
                    // Both `ref_obj` (e.g. inc-stmt `i = i + 1`) and `ref_var`
                    // (e.g. init-stmt `int i = 0`) reference a variable by name.
                    if (auto ref = dynamic_cast<const ref_obj*>(assign->Lhs())) {
                        lhs_name = std::string(ref->VpiName());
                    } else {
                        // ref_var inherits from `variables` not `ref_obj`; use
                        // base `any` interface for the name.
                        lhs_name = std::string(assign->Lhs()->VpiName());
                    }
                } else if (lhs_type == vpiHierPath) {
                    // Struct-member write on a function LOCAL
                    // (`res.exp_bits = ...` in fpnew_pkg::super_format):
                    // resolve the member's offset/width from the local's
                    // struct typespec and splice like a range write.
                    // Previously unhandled — super_format evaluated to 0 and
                    // every SUPER_* width localparam in fpnew_cast_multi
                    // collapsed.
                    auto hp = any_cast<const UHDM::hier_path*>(assign->Lhs());
                    if (hp && hp->Path_elems() && hp->Path_elems()->size() >= 2 &&
                        (*hp->Path_elems())[0]->UhdmType() == uhdmref_obj) {
                        auto base_r = any_cast<const ref_obj*>((*hp->Path_elems())[0]);
                        std::string bn = std::string(base_r->VpiName());
                        std::string mpath;
                        bool ok = true;
                        // The LAST element may be one bit of the field
                        // (`r.f(i) := '1'`, #2207).
                        const UHDM::bit_select* tail_bs = nullptr;
                        for (size_t t = 1; t < hp->Path_elems()->size(); t++) {
                            const UHDM::any* el = (*hp->Path_elems())[t];
                            if (el->UhdmType() != uhdmref_obj) {
                                if (t + 1 == hp->Path_elems()->size() && el->UhdmType() == uhdmbit_select)
                                    tail_bs = any_cast<const UHDM::bit_select*>(el);
                                else {
                                    ok = false;
                                    break;
                                }
                            }
                            if (t > 1) mpath += ".";
                            mpath += std::string(el->VpiName());
                        }
                        const UHDM::typespec* bts = nullptr;
                        if (auto ag = base_r->Actual_group()) {
                            const UHDM::ref_typespec* rt = nullptr;
                            if (auto sv = dynamic_cast<const UHDM::struct_var*>(ag)) rt = sv->Typespec();
                            else if (auto lv = dynamic_cast<const UHDM::logic_var*>(ag)) rt = lv->Typespec();
                            else if (auto io = dynamic_cast<const UHDM::io_decl*>(ag)) rt = io->Typespec();
                            if (rt) bts = rt->Actual_typespec();
                        }
                        int moff = 0, mw = 0;
                        const UHDM::typespec* fts = nullptr;
                        bool rec_local = ok && local_vars.count(bn) && base_r->Actual_group() &&
                            vhdl_record_local_field(base_r->Actual_group(), mpath, moff, mw);
                        if (ok && local_vars.count(bn) &&
                            (rec_local || (bts &&
                             calculate_struct_member_offset(bts, mpath,
                                                            current_instance,
                                                            moff, mw, &fts))) &&
                            mw > 0) {
                            if (tail_bs) {
                                int fl = 0, fr = 0;
                                RTLIL::Const ix = tail_bs->VpiIndex()
                                    ? evaluate_single_operand(tail_bs->VpiIndex(), local_vars) : RTLIL::Const();
                                // An element is mw / n bits: one bit of a
                                // bit_vector field, an integer of an
                                // integer_vector one (#2338, whose writes
                                // were dropped).
                                int n_el = std::abs(fl - fr) + 1;
                                if (fts && attribute_prefix_range(fts, fl, fr) &&
                                    (n_el = std::abs(fl - fr) + 1) > 0 && mw % n_el == 0 &&
                                    ix.size() > 0 && ix.is_fully_def()) {
                                    int ew = mw / n_el;
                                    int i = (int)const_as_int64(ix);
                                    int pos = fl >= fr ? i - fr : fr - i;   // the RIGHT bound at the LSB
                                    if (pos >= 0 && pos < n_el) {
                                        lhs_name = bn;
                                        lhs_is_range = true;
                                        lhs_range_offset = moff + pos * ew;
                                        lhs_range_width = ew;
                                    }
                                }
                            } else {
                                lhs_name = bn;
                                lhs_is_range = true;
                                lhs_range_offset = moff;
                                lhs_range_width = mw;
                                lhs_field_ts = fts;
                            }
                        }
                    }
                } else if (lhs_type == vpiPartSelect) {
                    // `instr[6:0] = OPCODE_OP_IMM` — constant-range write to a
                    // function local.  Previously unhandled: lhs_name stayed
                    // empty, the write was silently dropped, and the function
                    // returned its zero seed (Pavona/Ibex compressed_decoder's
                    // cm_zero_a0/cm_ret_ra — zero-arg, so const-folded —
                    // emitted 32'h0 instead of `li a0,0` / `ret`).
                    const part_select* ps = any_cast<const part_select*>(assign->Lhs());
                    lhs_name = std::string(!ps->VpiName().empty() ? ps->VpiName()
                                                                  : ps->VpiDefName());
                    RTLIL::Const lval = evaluate_single_operand(
                        any_cast<const expr*>(ps->Left_range()), local_vars);
                    RTLIL::Const rval = evaluate_single_operand(
                        any_cast<const expr*>(ps->Right_range()), local_vars);
                    if (!lhs_name.empty() && lval.size() > 0 && rval.size() > 0) {
                        int l = lval.as_int(), r = rval.as_int();
                        lhs_is_range = true;
                        lhs_range_offset = std::min(l, r);
                        lhs_range_width = std::abs(l - r) + 1;
                        // A local with no declaration initializer is not yet
                        // in local_vars; materialize it at its declared width
                        // so the splice has a target.
                        if (!local_vars.count(lhs_name) && ps->Actual_group()) {
                            int w = get_width(ps->Actual_group(), current_instance);
                            if (w > 0)
                                local_vars[lhs_name] = RTLIL::Const(0, w);
                        }
                        // #2420: a slice of a VHDL vector or STRING local with a
                        // known range (`r(2 to 2) := ...` of `string(1 to n)`):
                        // the left element is on top, and a character is 8
                        // bits.  As raw bit indices it wrote one bit at
                        // offset 2 (nvc null3's encode).
                        const typespec* vts = nullptr;
                        if (auto ve = dynamic_cast<const expr*>(ps->Actual_group()); ve && ve->Typespec())
                            vts = ve->Typespec()->Actual_typespec();
                        int64_t l0 = 0, r0 = 0;
                        bool have_rng = false;
                        if (vhdl_local_ranges_.count(lhs_name)) {
                            l0 = vhdl_local_ranges_.at(lhs_name).first;
                            r0 = vhdl_local_ranges_.at(lhs_name).second;
                            have_rng = true;
                        } else if (is_vhdl_source(ps) && vts) {
                            const VectorOfrange* rgs = nullptr;
                            if (auto st = dynamic_cast<const string_typespec*>(vts)) rgs = st->Ranges();
                            else if (auto lt = dynamic_cast<const logic_typespec*>(vts)) rgs = lt->Ranges();
                            else if (auto bt = dynamic_cast<const bit_typespec*>(vts)) rgs = bt->Ranges();
                            if (rgs && rgs->size() == 1) {
                                RTLIL::Const lc = (*rgs)[0]->Left_expr() ? evaluate_single_operand((*rgs)[0]->Left_expr(), local_vars) : RTLIL::Const();
                                RTLIL::Const rc = (*rgs)[0]->Right_expr() ? evaluate_single_operand((*rgs)[0]->Right_expr(), local_vars) : RTLIL::Const();
                                if (lc.size() && rc.size() && lc.is_fully_def() && rc.is_fully_def()) {
                                    l0 = lc.size() >= 32 ? const_as_int64(lc) : lc.as_int(true);
                                    r0 = rc.size() >= 32 ? const_as_int64(rc) : rc.as_int(true);
                                    have_rng = true;
                                }
                            }
                        }
                        if (is_vhdl_source(ps) && have_rng &&
                            !array_local_element_widths.count(lhs_name) && local_vars.count(lhs_name)) {
                            const int ew = dynamic_cast<const string_typespec*>(vts) ? 8 : 1;
                            const int64_t n = (l0 > r0 ? l0 - r0 : r0 - l0) + 1;
                            const bool asc = l0 < r0 || (l0 == r0 && l <= r);
                            const int64_t pa = asc ? l - l0 : l0 - l, pb = asc ? r - l0 : l0 - r;
                            const int64_t pmin = std::min(pa, pb), pmax = std::max(pa, pb);
                            if (n * ew == local_vars.at(lhs_name).size() && pmin >= 0 && pmax < n) {
                                lhs_range_offset = (int)((n - 1 - pmax) * ew);
                                lhs_range_width = (int)((pmax - pmin + 1) * ew);
                            }
                        }
                    } else {
                        // Non-constant range: cannot const-evaluate this
                        // write; drop the statement (pre-existing behaviour).
                        lhs_name.clear();
                    }
                } else if (lhs_type == vpiBitSelect) {
                    const bit_select* bs = any_cast<const bit_select*>(assign->Lhs());
                    lhs_name = std::string(bs->VpiName());
                    is_bit_select = true;
                    if (bs->VpiIndex()) {
                        RTLIL::Const idx_val = evaluate_single_operand(bs->VpiIndex(), local_vars);
                        bit_index = idx_val.as_int();
                    }
                    // Detect array-element write: `state[i] = <value>`.
                    // A packed multi-dim local that is a plain bit_var /
                    // logic_var (`bit [N-1:0][15:0] list`) is registered by
                    // the generic branch of register_function_local with its
                    // inner element width, but this gate keyed on the
                    // variable KIND and refused it -- so `list[i] = chunk`
                    // still wrote ONE bit (rggen_or_reducer's reduction
                    // schedule became a bitmask).  A registered width > 1
                    // means an element write, whatever the kind.
                    if ((((bs->Actual_group() &&
                           (bs->Actual_group()->UhdmType() == uhdmarray_var ||
                            bs->Actual_group()->UhdmType() == uhdmpacked_array_var)) ||
                          array_local_unpacked_names.count(lhs_name)) &&
                         array_local_element_widths.count(lhs_name)) ||
                        (array_local_element_widths.count(lhs_name) &&
                         array_local_element_widths[lhs_name] > 1)) {
                        lhs_is_array_element = true;
                        lhs_array_element_width = array_local_element_widths[lhs_name];
                        int slot = array_local_slot(lhs_name, bit_index);
                        // Out of range: an offset every bit of which is
                        // dropped by the splice below.
                        lhs_array_offset = slot < 0 ? INT_MIN / 2
                                                    : slot * lhs_array_element_width;
                    }
                } else if (assign->Lhs()->VpiType() == vpiVarSelect) {
                    // `state[i][j]` — element `i`, bit `j` within the element.
                    const var_select* vs = any_cast<const var_select*>(assign->Lhs());
                    lhs_name = std::string(vs->VpiName());
                    // Refused, not dropped: a constant or a signal's initial
                    // value has no other way to get the value, and a fold that
                    // gives up leaves it undriven.
                    if (is_vhdl_source(vs) && vhdl_local_array_of_arrays_2idx(vs))
                        log_error("%s: '%s(..)(..)' writes an element of an element of a VHDL array of arrays in a "
                                  "function evaluated at compile time, which is not supported yet (#2320)\n",
                                  get_src_attribute(vs).c_str(), lhs_name.c_str());
                    std::vector<int> nd_idx;
                    int nd_flat = 0;
                    bool nd_hit = false;
                    int aoa_off = 0, aoa_w = 0;
                    const bool aoa_hit = vhdl_local_aoa_vector_select(vs, local_vars, aoa_off, aoa_w);
                    if (!aoa_hit && array_local_unpacked_dims.count(lhs_name) && vs->Exprs()) {
                        auto& dims = array_local_unpacked_dims.at(lhs_name);
                        if (vs->Exprs()->size() == dims.size()) {
                            for (auto e : *vs->Exprs())
                                nd_idx.push_back(evaluate_single_operand(e, local_vars).as_int());
                            nd_hit = flat_unpacked_index(dims, nd_idx, nd_flat);
                        }
                    }
                    if (aoa_hit) {
                        lhs_is_range = true;
                        lhs_range_offset = aoa_off;
                        lhs_range_width = aoa_w;
                    } else if (nd_hit) {
                        // `p[r][i] = v` on a multi-dim unpacked local: a whole
                        // element write at the flat element index.
                        lhs_is_array_element = true;
                        lhs_array_element_width = array_local_element_widths[lhs_name];
                        lhs_array_offset = nd_flat * lhs_array_element_width;
                        bit_index = nd_flat;
                    } else if (((vs->Actual_group() &&
                                 vs->Actual_group()->UhdmType() == uhdmarray_var) ||
                                array_local_unpacked_names.count(lhs_name)) &&
                        array_local_element_widths.count(lhs_name) &&
                        vs->Exprs() && vs->Exprs()->size() == 2) {
                        RTLIL::Const i0 = evaluate_single_operand((*vs->Exprs())[0], local_vars);
                        int elem_w = array_local_element_widths[lhs_name];
                        const UHDM::any* e1 = (*vs->Exprs())[1];
                        if (e1->VpiType() == vpiPartSelect && is_vhdl_source(vs)) {
                            // #2420: a slice of an element (`m(3)(3 downto 0)
                            // := ...`): the slice was read as one bit at index 0
                            // of an empty value.  Element i0 sits at
                            // (i0 - low) * elem_w; its bits from 0 up.
                            auto ps = any_cast<const part_select*>(e1);
                            RTLIL::Const lc = evaluate_single_operand(any_cast<const expr*>(ps->Left_range()), local_vars);
                            RTLIL::Const rc = evaluate_single_operand(any_cast<const expr*>(ps->Right_range()), local_vars);
                            int low = array_local_1d_bounds.count(lhs_name) ? array_local_1d_bounds.at(lhs_name).first : 0;
                            // Only a descending element (`std_logic_vector(7
                            // downto 0)`): bit j is at j.  An ascending one
                            // keeps its left bit on top.
                            bool desc = false;
                            if (auto av = dynamic_cast<const array_var*>(vs->Actual_group()); av && av->Typespec())
                                if (auto at = dynamic_cast<const array_typespec*>(av->Typespec()->Actual_typespec());
                                    at && at->Elem_typespec())
                                    if (const typespec* et = at->Elem_typespec()->Actual_typespec()) {
                                        const VectorOfrange* rg = nullptr;
                                        if (auto lt = dynamic_cast<const logic_typespec*>(et)) rg = lt->Ranges();
                                        else if (auto bt = dynamic_cast<const bit_typespec*>(et)) rg = bt->Ranges();
                                        if (rg && rg->size() == 1) {
                                            RTLIL::Const el = evaluate_single_operand((*rg)[0]->Left_expr(), local_vars);
                                            RTLIL::Const er = evaluate_single_operand((*rg)[0]->Right_expr(), local_vars);
                                            desc = el.size() && er.size() && el.is_fully_def() && er.is_fully_def() &&
                                                   el.as_int(true) >= er.as_int(true) && er.as_int(true) == 0;
                                        }
                                    }
                            if (desc && lc.size() && rc.size() && lc.is_fully_def() && rc.is_fully_def() && i0.is_fully_def()) {
                                int l = lc.as_int(), r = rc.as_int();
                                lhs_is_range = true;
                                lhs_elem_slice = true;
                                lhs_range_offset = (i0.as_int() - low) * elem_w + std::min(l, r);
                                lhs_range_width = std::abs(l - r) + 1;
                            } else {
                                feval_unsupported_ = true;
                                lhs_name.clear();
                            }
                        } else {
                        RTLIL::Const i1 = evaluate_single_operand(e1, local_vars);
                        lhs_is_array_bit = true;
                        lhs_array_bit_offset = i0.as_int() * elem_w + i1.as_int();
                        }
                    } else if (array_local_element_widths.count(lhs_name) &&
                               vs->Exprs() && vs->Exprs()->size() == 2) {
                        // `result[i][j]` / `result[i][hi:lo]` on a packed
                        // multi-dim local (BitSelectPartSelectInFunction).
                        int elem_w = array_local_element_widths[lhs_name];
                        int base = evaluate_single_operand((*vs->Exprs())[0], local_vars).as_int() * elem_w;
                        const UHDM::any* e1 = (*vs->Exprs())[1];
                        if (e1->VpiType() == vpiPartSelect) {
                            auto ps = any_cast<const part_select*>(e1);
                            int l = evaluate_single_operand(any_cast<const expr*>(ps->Left_range()), local_vars).as_int();
                            int r = evaluate_single_operand(any_cast<const expr*>(ps->Right_range()), local_vars).as_int();
                            lhs_is_range = true;
                            lhs_range_offset = base + std::min(l, r);
                            lhs_range_width = std::abs(l - r) + 1;
                        } else {
                            lhs_is_array_bit = true;
                            lhs_array_bit_offset = base +
                                evaluate_single_operand(e1, local_vars).as_int();
                        }
                    }
                } else if (dynamic_cast<const UHDM::variables*>(assign->Lhs())) {
                    // The LHS is the variable itself (a declaration initializer
                    // `logic [4:0][1:0] c = 10'h100` stores the var, not a
                    // ref_obj) — treat as a full-variable assignment so the init
                    // value lands in local_vars (SelectGivenBySelectOnParameterInFunction).
                    lhs_name = std::string(assign->Lhs()->VpiName());
                }
            }

            // Evaluate RHS
            RTLIL::Const rhs_value;
            if (assign->Rhs()) {
                if (assign->Rhs()->VpiType() == vpiOperation) {
                    const operation* op = any_cast<const operation*>(assign->Rhs());
                    // A whole-variable aggregate target: its own type lays
                    // the aggregate out (#2206).
                    if (op->VpiOpType() == vpiAssignmentPatternOp && !lhs_name.empty() &&
                        !lhs_is_range && !lhs_is_array_bit && assign->Lhs() &&
                        assign->Lhs()->VpiType() == vpiRefObj) {
                        const typespec* lts = nullptr;
                        if (auto ag = any_cast<const ref_obj*>(assign->Lhs())->Actual_group())
                            if (auto ve = dynamic_cast<const expr*>(ag); ve && ve->Typespec())
                                lts = ve->Typespec()->Actual_typespec();
                        rhs_value = evaluate_pattern_const(op, lts, local_vars);
                        // A local sized by a FORMAL (`res : std_logic_vector
                        // (len - 1 downto 0)`) measures nothing from its type
                        // outside the call; its declaration gave it its width
                        // (#2420: GhdlSynth aggr02's gen_mask).
                        if (rhs_value.size() == 0 && lts && local_vars.count(lhs_name) &&
                            local_vars.at(lhs_name).size() > 0 && is_vhdl_source(op))
                            rhs_value = evaluate_pattern_const(op, lts, local_vars,
                                                               local_vars.at(lhs_name).size());
                    }
                    // A whole record FIELD target (`r.f := (1, 2, 3)`, #2338):
                    // the field's type lays the aggregate out.  Untyped, its
                    // integers were packed at their own widths and the field
                    // read 0.
                    if (rhs_value.size() == 0 && op->VpiOpType() == vpiAssignmentPatternOp &&
                        lhs_is_range && lhs_field_ts && is_vhdl_source(op))
                        rhs_value = evaluate_pattern_const(op, lhs_field_ts, local_vars, lhs_range_width);
                    // #2420: an aggregate into one ELEMENT of an array local
                    // (`r(i) := (a => i, b => "1010")`, `y(0) := (others =>
                    // '1')`) or into a SLICE of one (`res(len downto 0) :=
                    // (others => '1')`): the local's element type lays it out.
                    if (rhs_value.size() == 0 && op->VpiOpType() == vpiAssignmentPatternOp &&
                        is_vhdl_source(op) && (lhs_is_array_element || (lhs_is_range && !lhs_field_ts)) &&
                        assign->Lhs()) {
                        const typespec* lts = nullptr;
                        if (auto ro = dynamic_cast<const ref_obj*>(assign->Lhs()))
                            if (auto ag = ro->Actual_group())
                                if (auto ve = dynamic_cast<const expr*>(ag); ve && ve->Typespec())
                                    lts = ve->Typespec()->Actual_typespec();
                        const typespec* ets = nullptr;
                        if (auto at = dynamic_cast<const array_typespec*>(lts))
                            ets = at->Elem_typespec() ? at->Elem_typespec()->Actual_typespec() : nullptr;
                        if (lhs_is_array_element && ets && lhs_array_element_width > 0) {
                            // The element type sized by this call's formals
                            // (`array (natural range <>) of bit_vector(dataw-1
                            // downto 0)`) must agree with the width the local
                            // was declared with; a local laid out at another
                            // element width cannot hold it (nvc issue94: one
                            // bit per element), so the fold gives up.
                            const int ew_native = vhdl_eval_type_width(ets, local_vars);
                            if (ew_native > 0 && ew_native != lhs_array_element_width) {
                                log_warning("compile-time evaluation: element of '%s' is %d bits by its type "
                                            "but %d bits as declared (#2423)\n", lhs_name.c_str(), ew_native,
                                            lhs_array_element_width);
                                feval_unsupported_ = true;
                            } else
                            rhs_value = evaluate_pattern_const(op, ets, local_vars, lhs_array_element_width);
                        } else if (lhs_is_range && lhs_range_width > 0 && op->Operands()) {
                            // A slice: positional elements and `others`, one bit
                            // each for a logic/bit vector, an element each else.
                            int ew = 1;
                            if (ets && !lhs_elem_slice) ew = vhdl_eval_type_width(ets, local_vars);
                            bool tags_ok = true;
                            const any* oth = nullptr;
                            std::vector<const any*> posl;
                            for (auto o : *op->Operands()) {
                                if (auto tp = dynamic_cast<const tagged_pattern*>(o)) {
                                    std::string tn = tp->Typespec() ? std::string(tp->Typespec()->VpiName()) : "";
                                    if (tn == "default" && tp->Pattern()) oth = tp->Pattern();
                                    else tags_ok = false;
                                } else {
                                    posl.push_back(o);
                                }
                            }
                            const int cnt = ew > 0 ? lhs_range_width / ew : 0;
                            if (tags_ok && cnt > 0 && cnt * ew == lhs_range_width && (int)posl.size() <= cnt &&
                                (oth || (int)posl.size() == cnt)) {
                                RTLIL::SigSpec acc;
                                bool ok = true;
                                for (int k = cnt - 1; ok && k >= 0; k--) {
                                    const any* e = k < (int)posl.size() ? posl[k] : oth;
                                    RTLIL::Const c = e->VpiType() == vpiOperation
                                        ? evaluate_operation_const(any_cast<const operation*>(e), local_vars)
                                        : evaluate_single_operand(e, local_vars);
                                    if (c.empty() || !c.is_fully_def()) { ok = false; break; }
                                    RTLIL::SigSpec part(c);
                                    if (part.size() < ew) part.extend_u0(ew, (c.flags & RTLIL::CONST_FLAG_SIGNED) != 0);
                                    else part = part.extract(0, ew);
                                    acc.append(part);   // the last element below
                                }
                                if (ok && acc.size() == lhs_range_width) rhs_value = acc.as_const();
                            }
                        }
                    }
                    if (rhs_value.size() == 0)
                        rhs_value = evaluate_operation_const(op, local_vars);
                } else if (assign->Rhs()->VpiType() == vpiConstant) {
                    const constant* c = any_cast<const constant*>(assign->Rhs());
                    RTLIL::SigSpec sig = import_constant(c);
                    if (sig.is_fully_const()) {
                        rhs_value = sig.as_const();
                    }
                } else if (assign->Rhs()->VpiType() == vpiRefObj) {
                    const ref_obj* ref = any_cast<const ref_obj*>(assign->Rhs());
                    std::string var_name = std::string(ref->VpiName());
                    if (local_vars.count(var_name)) {
                        rhs_value = local_vars[var_name];
                        if (is_vhdl_source(ref) && vhdl_whole_string_formal(ref))
                            rhs_value = reverse_chars8(rhs_value);
                    } else {
                        // Not a local — could be an enum const or package parameter.
                        rhs_value = evaluate_single_operand(ref, local_vars);
                    }
                } else if (assign->Rhs()->VpiType() == vpiFuncCall) {
                    const func_call* fc = any_cast<const func_call*>(assign->Rhs());
                    rhs_value = evaluate_recursive_function_call(fc, local_vars);
                } else {
                    // Everything else evaluate_single_operand knows: bit/var/
                    // part-selects, hier_paths, and crucially sys_func_calls —
                    // `res = unsigned'(maximum(...))` reaches Surelog's UHDM as
                    // a $unsigned sys_func_call wrapping the func_call, and the
                    // old routing left rhs_value EMPTY (fpnew multifmt LANE
                    // widths folded to 0 and `[LANE_WIDTH-1:0]` crashed on a
                    // negative extract).
                    rhs_value = evaluate_single_operand(assign->Rhs(), local_vars);
                }
            }

            // Compound assignment (`res[i] |= x`, `acc += x`): combine the RHS
            // with the CURRENT target value before storing.  The executor
            // previously ignored VpiOpType and stored the bare RHS — inside
            // fpnew_pkg::get_conv_lane_int_formats' (ifmt, fmt) double loop
            // the LAST fmt iteration clobbered the accumulated |= bits, so
            // only the int format matching the final fp format survived
            // (IntFmtConfig stamped 0010 instead of 1111).
            if (int aop = assign->VpiOpType();
                aop != 0 && !lhs_name.empty() && local_vars.count(lhs_name) &&
                rhs_value.size() > 0) {
                RTLIL::Const cur;
                bool have_cur = false;
                if (is_bit_select) {
                    RTLIL::Const& t = local_vars[lhs_name];
                    if (bit_index >= 0 && bit_index < t.size()) {
                        cur = RTLIL::Const(t[bit_index] == RTLIL::S1 ? 1 : 0, 1);
                        have_cur = true;
                    }
                } else if (!lhs_is_array_element && !lhs_is_range &&
                           !lhs_is_array_bit) {
                    cur = local_vars[lhs_name];
                    have_cur = true;
                }
                if (have_cur) {
                    int w = std::max(cur.size(), rhs_value.size());
                    auto bit_at = [](const RTLIL::Const& c, int i) {
                        return i < c.size() && c[i] == RTLIL::S1;
                    };
                    auto bitwise = [&](char op) {
                        RTLIL::Const r(0, w);
                        for (int b = 0; b < w; b++) {
                            bool x = bit_at(cur, b), y = bit_at(rhs_value, b);
                            bool v = op == '|' ? (x || y)
                                   : op == '&' ? (x && y) : (x != y);
                            r.set(b, v ? RTLIL::S1 : RTLIL::S0);
                        }
                        return r;
                    };
                    switch (aop) {
                        case vpiBitOrOp:  rhs_value = bitwise('|'); break;
                        case vpiBitAndOp: rhs_value = bitwise('&'); break;
                        case vpiBitXorOp: rhs_value = bitwise('^'); break;
                        case vpiAddOp:
                            rhs_value = RTLIL::Const(
                                (long long)cur.as_int() + rhs_value.as_int(), w);
                            break;
                        case vpiSubOp:
                            rhs_value = RTLIL::Const(
                                (long long)cur.as_int() - rhs_value.as_int(), w);
                            break;
                        case vpiMultOp:
                            rhs_value = RTLIL::Const(
                                (long long)cur.as_int() * rhs_value.as_int(), w);
                            break;
                        default: break;
                    }
                }
            }

            // Perform assignment
            if (!lhs_name.empty()) {
                if (lhs_is_array_element) {
                    // `state[i] = rhs` on a flattened array: splice
                    // `element_width` bits of rhs at `i * element_width`.
                    if (local_vars.count(lhs_name)) {
                        RTLIL::Const& target = local_vars[lhs_name];
                        int ew = lhs_array_element_width;
                        for (int b = 0; b < ew; b++) {
                            int dst = lhs_array_offset + b;
                            if (dst < 0 || dst >= target.size()) continue;
                            RTLIL::State bit = (b < rhs_value.size()) ? rhs_value[b] : RTLIL::S0;
                            target.set(dst, bit);
                        }
                    }
                    uhdm_trace("    Assigned %s[%d] (element @bit %d, w=%d) = %s\n",
                        lhs_name.c_str(), bit_index, lhs_array_offset, lhs_array_element_width,
                        rhs_value.size() > 0 ? rhs_value.as_string().c_str() : "(empty)");
                } else if (lhs_is_range) {
                    // `result[i][hi:lo] = rhs` — splice rhs into the bit range.
                    // Never splice an EMPTY rhs (a failed evaluation): that
                    // would zero the range instead of leaving it unchanged.
                    if (rhs_value.size() > 0 && local_vars.count(lhs_name)) {
                        RTLIL::Const& target = local_vars[lhs_name];
                        for (int b = 0; b < lhs_range_width; b++) {
                            int dst = lhs_range_offset + b;
                            if (dst >= 0 && dst < target.size())
                                target.set(dst, b < (int)rhs_value.size() ? rhs_value[b] : RTLIL::S0);
                        }
                    }
                    uhdm_trace("    Assigned %s [%d +: %d] = %s\n", lhs_name.c_str(),
                        lhs_range_offset, lhs_range_width,
                        rhs_value.size() > 0 ? rhs_value.as_string().c_str() : "(empty)");
                } else if (lhs_is_array_bit) {
                    // `state[i][j] = rhs[0]` on a flattened array.
                    if (local_vars.count(lhs_name)) {
                        RTLIL::Const& target = local_vars[lhs_name];
                        if (lhs_array_bit_offset >= 0 && lhs_array_bit_offset < target.size())
                            target.set(lhs_array_bit_offset,
                                       rhs_value.is_fully_zero() ? RTLIL::S0 : RTLIL::S1);
                    }
                    uhdm_trace("    Assigned %s @bit %d = %s\n", lhs_name.c_str(), lhs_array_bit_offset,
                        rhs_value.size() > 0 ? rhs_value.as_string().c_str() : "(empty)");
                } else if (is_bit_select) {
                    // Bit-select assignment: update specific bit of the variable
                    if (local_vars.count(lhs_name)) {
                        RTLIL::Const& target = local_vars[lhs_name];
                        if (bit_index >= 0 && bit_index < target.size()) {
                            target.set(bit_index, rhs_value.is_fully_zero() ? RTLIL::S0 : RTLIL::S1);
                        }
                    } else {
                        // lhs_name is not a function-local variable — it's a module-level
                        // signal (e.g. an output reg written as a side effect).  Record
                        // the write in const_eval_module_writes for later application.
                        auto& slot = const_eval_module_writes[lhs_name];
                        if (bit_index >= (int)slot.size())
                            slot.resize(bit_index + 1, -1);
                        slot[bit_index] = rhs_value.is_fully_zero() ? 0 : 1;
                    }
                    uhdm_trace("    Assigned %s[%d] = %s\n", lhs_name.c_str(), bit_index,
                        rhs_value.size() > 0 ? rhs_value.as_string().c_str() : "(empty)");
                } else if (rhs_value.size() > 0 || !local_vars.count(lhs_name)) {
                    // Never clobber a tracked value with an EMPTY one (a
                    // failed RHS evaluation): keeping the previous value
                    // matches the pre-existing behaviour of not executing the
                    // statement, instead of poisoning every later use.
                    // Size the value to the DECLARED width of a block local:
                    // `reg [DATA_WIDTH-1:0] data_val; data_val = 0;` took the
                    // 64-bit literal as its new width, the following
                    // `data_val[i] = ...` bit writes landed in the low bits,
                    // and `{data_val, state_val}` grew to 128 bits — the
                    // function result kept only its low bits and the data
                    // half of verilog-ethernet lfsr's REVERSE masks was lost.
                    auto dw = local_declared_widths.find(lhs_name);
                    if (dw != local_declared_widths.end() && rhs_value.size() > 0 &&
                        rhs_value.size() != dw->second) {
                        bool sgn = (rhs_value.flags & RTLIL::CONST_FLAG_SIGNED) != 0;
                        RTLIL::Const rv = rhs_value;
                        if (rv.size() > dw->second)
                            rv = rv.extract(0, dw->second);
                        if (rv.size() < dw->second) {
                            std::vector<RTLIL::State> bits(rv.begin(), rv.end());
                            RTLIL::State fill = sgn && !bits.empty() ? bits.back() : RTLIL::S0;
                            bits.resize(dw->second, fill);
                            rv = RTLIL::Const(bits);
                        }
                        rhs_value = rv;
                    }
                    local_vars[lhs_name] = rhs_value;
                    uhdm_trace("    Assigned %s = %s\n", lhs_name.c_str(),
                        rhs_value.size() > 0 ? rhs_value.as_string().c_str() : "(empty)");
                }
            }

            return rhs_value;
        }
        
        case vpiIf: {
            // if without else: use if_stmt class
            const if_stmt* is = any_cast<const if_stmt*>(stmt);

            RTLIL::Const cond_value;
            if (is->VpiCondition()) {
                if (is->VpiCondition()->VpiType() == vpiOperation) {
                    const operation* op = any_cast<const operation*>(is->VpiCondition());
                    cond_value = evaluate_operation_const(op, local_vars);
                } else {
                    // Handles refs, bit/part-selects, hier_paths, constants —
                    // `if (cfg[i])` (fpnew_pkg max_fp_width) fell through the
                    // old ref-only branch, left cond_value EMPTY, and the body
                    // never ran, so every enabled-format width folded to 0.
                    cond_value = evaluate_single_operand(is->VpiCondition(), local_vars);
                }
            }

            if (vhdl_undef_condition(stmt, cond_value)) break;
            if (!cond_value.is_fully_zero()) {
                if (is->VpiStmt()) {
                    return evaluate_function_stmt(is->VpiStmt(), local_vars, func_name);
                }
            }
            break;
        }

        case vpiIfElse: {
            const if_else* ie = any_cast<const if_else*>(stmt);

            RTLIL::Const cond_value;
            if (ie->VpiCondition()) {
                if (ie->VpiCondition()->VpiType() == vpiOperation) {
                    const operation* op = any_cast<const operation*>(ie->VpiCondition());
                    cond_value = evaluate_operation_const(op, local_vars);
                } else {
                    // Same as vpiIf: bit/part-selects etc. must evaluate, not
                    // silently read as empty/false.
                    cond_value = evaluate_single_operand(ie->VpiCondition(), local_vars);
                }
            }

            if (vhdl_undef_condition(stmt, cond_value)) break;
            if (!cond_value.is_fully_zero()) {
                if (ie->VpiStmt()) {
                    return evaluate_function_stmt(ie->VpiStmt(), local_vars, func_name);
                }
            } else {
                if (ie->VpiElseStmt()) {
                    return evaluate_function_stmt(ie->VpiElseStmt(), local_vars, func_name);
                }
            }
            break;
        }
        
        case vpiBegin:
        case vpiNamedBegin: {
            // Both begin and named_begin blocks create a new scope where variables can shadow outer ones
            // Create a copy of local_vars for this block's scope
            std::map<std::string, RTLIL::Const> block_vars = local_vars;
            
            // Track which variables are local to this block (for scope management)
            std::set<std::string> local_only_vars;
            
            // Handle both begin and named_begin blocks
            VectorOfvariables* block_variables = nullptr;
            if (stmt->VpiType() == vpiNamedBegin) {
                const named_begin* nbg = any_cast<const named_begin*>(stmt);
                if (nbg) {
                    block_variables = nbg->Variables();
                    if (!nbg->VpiName().empty()) {
                        uhdm_trace("    Entering named block: %s\n", std::string(nbg->VpiName()).c_str());
                    }
                }
            } else {
                const begin* bg = any_cast<const begin*>(stmt);
                if (bg) {
                    block_variables = bg->Variables();
                }
            }
            
            // Process local variable declarations (applies to both begin and named_begin)
            if (block_variables) {
                for (auto var : *block_variables) {
                    std::string var_name = std::string(var->VpiName());
                    int width = declare_function_local(var, block_vars);

                    // Initialize the local variable to 0
                    block_vars[var_name] = RTLIL::Const(0, width);
                    local_only_vars.insert(var_name);
                    if (width > 0) local_declared_widths[var_name] = width;
                    uhdm_trace("    Declared local variable %s in block scope (width=%d, shadows outer scope)\n",
                        var_name.c_str(), width);
                }
            }
            
            // Execute all statements in the block
            VectorOfany* stmts = begin_block_stmts(stmt);
            if (stmts) {
                RTLIL::Const last_result;
                for (auto s : *stmts) {
                    last_result = evaluate_function_stmt(s, block_vars, func_name);
                    // A break/continue stops executing the rest of this block;
                    // the enclosing loop consumes the flag.
                    if (func_loop_break_ || func_loop_continue_ || func_returned_) break;
                }

                // Copy any updates to non-local variables back to the parent scope
                // Local variables declared in this block should not affect the parent scope
                for (auto& [name, value] : block_vars) {
                    if (local_only_vars.find(name) == local_only_vars.end()) {
                        // This variable is not local to this block, update parent scope
                        local_vars[name] = value;
                    }
                }
                
                return last_result;
            }
            break;
        }

        case vpiFor: {
            // for_stmt at function compile-time evaluation: run init, then
            // loop while condition holds, executing body and increment each
            // iteration.  Each statement re-uses the same `local_vars` so
            // updates to the loop variable persist across iterations.
            const for_stmt* fs = any_cast<const for_stmt*>(stmt);
            if (!fs) break;
            // Surelog populates either `VpiForInitStmt()` (single) or
            // `VpiForInitStmts()` (vector); same for inc.  Cover both.
            auto run_init_inc = [&](const any* single, VectorOfany* vec) {
                if (single) evaluate_function_stmt(single, local_vars, func_name);
                else if (vec) for (auto s : *vec) evaluate_function_stmt(s, local_vars, func_name);
            };
            run_init_inc(fs->VpiForInitStmt(), fs->VpiForInitStmts());
            RTLIL::Const last_result;
            const int max_iterations = 100000;
            int iterations = 0;
            while (iterations < max_iterations) {
                RTLIL::Const cond_value;
                if (fs->VpiCondition()) {
                    if (fs->VpiCondition()->VpiType() == vpiOperation) {
                        const operation* op = any_cast<const operation*>(fs->VpiCondition());
                        cond_value = evaluate_operation_const(op, local_vars);
                    } else {
                        cond_value = evaluate_single_operand(fs->VpiCondition(), local_vars);
                    }
                }
                uhdm_trace("    for cond = %s\n", cond_value.as_string().c_str());
                if (vhdl_undef_condition(stmt, cond_value)) break;
                if (cond_value.size() == 0 || cond_value.is_fully_zero()) break;
                if (fs->VpiStmt())
                    last_result = evaluate_function_stmt(fs->VpiStmt(), local_vars, func_name);
                if (func_loop_break_) { func_loop_break_ = false; break; }
                if (func_returned_) break;
                if (func_loop_continue_) func_loop_continue_ = false;  // fall through to inc
                run_init_inc(fs->VpiForIncStmt(), fs->VpiForIncStmts());
                iterations++;
            }
            if (iterations >= max_iterations) {
                log_warning("For loop iteration limit (%d) reached in compile-time evaluation of function '%s'\n",
                            max_iterations, func_name.c_str());
            }
            return last_result;
        }

        case vpiWhile: {
            const while_stmt* ws = any_cast<const while_stmt*>(stmt);
            if (!ws) break;

            RTLIL::Const last_result;
            int iterations = 0;
            const int max_iterations = 10000;

            while (iterations < max_iterations) {
                // Evaluate condition
                RTLIL::Const cond_value;
                if (ws->VpiCondition()) {
                    if (ws->VpiCondition()->VpiType() == vpiOperation) {
                        const operation* op = any_cast<const operation*>(ws->VpiCondition());
                        cond_value = evaluate_operation_const(op, local_vars);
                    } else {
                        cond_value = evaluate_single_operand(ws->VpiCondition(), local_vars);
                    }
                }

                if (mode_debug) log("    while cond = %s\n", cond_value.as_string().c_str());
                if (vhdl_undef_condition(stmt, cond_value)) break;
                if (cond_value.is_fully_zero()) break;

                // Execute body
                if (ws->VpiStmt()) {
                    last_result = evaluate_function_stmt(ws->VpiStmt(), local_vars, func_name);
                }
                if (func_loop_break_) { func_loop_break_ = false; break; }
                if (func_returned_) break;
                if (func_loop_continue_) func_loop_continue_ = false;
                iterations++;
            }

            if (iterations >= max_iterations) {
                log_warning("While loop iteration limit (%d) reached in compile-time evaluation of function '%s'\n",
                           max_iterations, func_name.c_str());
            }

            return last_result;
        }

        case vpiRepeat: {
            const UHDM::repeat* rp = any_cast<const UHDM::repeat*>(stmt);
            if (!rp) break;

            // Evaluate repeat count
            RTLIL::Const count_value;
            if (rp->VpiCondition()) {
                count_value = evaluate_single_operand(rp->VpiCondition(), local_vars);
            }

            int repeat_count = count_value.as_int();
            if (repeat_count < 0) repeat_count = 0;

            const int max_count = 10000;
            if (repeat_count > max_count) {
                log_warning("Repeat count (%d) exceeds limit (%d) in compile-time evaluation of function '%s'\n",
                           repeat_count, max_count, func_name.c_str());
                repeat_count = max_count;
            }

            RTLIL::Const last_result;
            for (int i = 0; i < repeat_count; i++) {
                if (rp->VpiStmt()) {
                    last_result = evaluate_function_stmt(rp->VpiStmt(), local_vars, func_name);
                }
                if (func_loop_break_) { func_loop_break_ = false; break; }
                if (func_returned_) break;
                if (func_loop_continue_) func_loop_continue_ = false;
            }

            return last_result;
        }

        case vpiCase: {
            // `case (sel) ... endcase` inside a function body was UNHANDLED —
            // it fell through to the default `return RTLIL::Const()`, so a
            // case-over-enum lookup function (fpnew_pkg::fp_width) evaluated
            // to 0 for EVERY input, poisoning the whole
            // get_conv_lane_int_formats chain (IntFmtConfig stamped 0000 and
            // fpnew_opgroup_multifmt_slice's cast lanes collapsed).
            const case_stmt* cs = any_cast<const case_stmt*>(stmt);
            if (!cs || !cs->VpiCondition()) return RTLIL::Const();
            RTLIL::Const sel;
            if (cs->VpiCondition()->VpiType() == vpiOperation)
                sel = evaluate_operation_const(
                    any_cast<const operation*>(cs->VpiCondition()), local_vars);
            else
                sel = evaluate_single_operand(cs->VpiCondition(), local_vars);
            if (sel.size() == 0) return RTLIL::Const();
            const case_item* def_item = nullptr;
            if (cs->Case_items()) {
                for (auto item : *cs->Case_items()) {
                    const case_item* ci = any_cast<const case_item*>(item);
                    if (!ci) continue;
                    if (!ci->VpiExprs() || ci->VpiExprs()->empty()) {
                        def_item = ci;
                        continue;
                    }
                    for (auto le : *ci->VpiExprs()) {
                        // A choice that can never match (see vhdl_std_ulogic_case_check).
                        if (vhdl_std_ulogic_case_check(cs, le)) continue;
                        RTLIL::Const lv;
                        if (le->VpiType() == vpiOperation)
                            lv = evaluate_operation_const(
                                any_cast<const operation*>(le), local_vars);
                        else
                            lv = evaluate_single_operand(le, local_vars);
                        if (lv.size() > 0 && case_const_matches(cs, sel, lv)) {
                            RTLIL::Const av = ci->Stmt()
                                ? evaluate_function_stmt(ci->Stmt(),
                                                         local_vars, func_name)
                                : RTLIL::Const();
                            return av;
                        }
                    }
                }
            }
            if (def_item && def_item->Stmt())
                return evaluate_function_stmt(def_item->Stmt(), local_vars,
                                              func_name);
            return RTLIL::Const();
        }

        case vpiBreak:
        case vpiContinue: {
            // VHDL `exit when c` / `next when c`: the condition is on the
            // statement, and the jump happens only when it holds.
            const expr* cond = stmt->VpiType() == vpiBreak
                                   ? any_cast<const break_stmt*>(stmt)->Condition()
                                   : any_cast<const continue_stmt*>(stmt)->Condition();
            if (cond) {
                RTLIL::Const c = cond->VpiType() == vpiOperation
                                     ? evaluate_operation_const(any_cast<const operation*>(cond), local_vars)
                                     : evaluate_single_operand(cond, local_vars);
                if (!c.as_bool()) return RTLIL::Const();
            }
            if (stmt->VpiType() == vpiBreak) func_loop_break_ = true;
            else func_loop_continue_ = true;
            return RTLIL::Const();
        }

        case vpiReturn: {
            // `return <expr>` — set the function's result variable (named after
            // the function) so evaluate_function_call picks it up.  Was
            // unhandled, so a function whose value comes via `return x` (rather
            // than `func = x`) evaluated to 0 (BreakWhile/ContinueWhile/...).
            const return_stmt* rs = any_cast<const return_stmt*>(stmt);
            if (rs && rs->VpiCondition()) {
                RTLIL::Const v;
                if (rs->VpiCondition()->VpiType() == vpiOperation &&
                    any_cast<const operation*>(rs->VpiCondition())->VpiOpType() == vpiAssignmentPatternOp) {
                    const function* fd = nullptr;
                    for (const any* p = rs->VpiParent(); p && !fd; p = p->VpiParent())
                        fd = dynamic_cast<const function*>(p);
                    const typespec* rts = nullptr;
                    if (fd && fd->Return() && fd->Return()->Typespec())
                        rts = fd->Return()->Typespec()->Actual_typespec();
                    v = evaluate_pattern_const(any_cast<const operation*>(rs->VpiCondition()), rts, local_vars);
                    if (v.size() > 0 && is_vhdl_source(rs)) fn_return_dims_ = last_pattern_dims_;
                }
                // A QUALIFIED aggregate returned whole (`return
                // int_vec_3'(a, b, c);`) is laid out as a plain one is,
                // against the return type: in the evaluator's layout, which
                // evaluate_function_call turns into the folded one.  Folded
                // by the cast, it was in the folded layout already and was
                // turned twice (NvcRegress func7: v(0) read c).  Only for a
                // one-dimensional constrained return type: that is the
                // turn's case, and an unconstrained one keeps the cast's.
                if (v.size() == 0 && is_vhdl_source(rs) && rs->VpiCondition()->VpiType() == vpiOperation)
                    if (auto cop = any_cast<const operation*>(rs->VpiCondition());
                        cop->VpiOpType() == vpiCastOp && cop->Operands() && cop->Operands()->size() == 1 &&
                        cop->Typespec())
                        if (auto agg = dynamic_cast<const operation*>((*cop->Operands())[0]);
                            agg && agg->VpiOpType() == vpiAssignmentPatternOp) {
                            const function* fd = nullptr;
                            for (const any* p = rs->VpiParent(); p && !fd; p = p->VpiParent())
                                fd = dynamic_cast<const function*>(p);
                            auto rat = fd && fd->Return() && fd->Return()->Typespec()
                                           ? dynamic_cast<const array_typespec*>(fd->Return()->Typespec()->Actual_typespec())
                                           : nullptr;
                            auto cat = dynamic_cast<const array_typespec*>(cop->Typespec()->Actual_typespec());
                            if (rat && cat && rat->Ranges() && rat->Ranges()->size() == 1 && cat->Ranges() &&
                                cat->Ranges()->size() == 1 && rat->Elem_typespec() &&
                                rat->Elem_typespec()->Actual_typespec() &&
                                !dynamic_cast<const array_typespec*>(rat->Elem_typespec()->Actual_typespec()))
                                v = evaluate_pattern_const(agg, rat, local_vars);
                        }
                if (v.size() == 0) {
                    if (rs->VpiCondition()->VpiType() == vpiOperation)
                        v = evaluate_operation_const(
                                any_cast<const operation*>(rs->VpiCondition()), local_vars);
                    else {
                        feval_nested_result_dims_.clear();
                        v = evaluate_single_operand(rs->VpiCondition(), local_vars);
                        if (is_vhdl_source(rs) && rs->VpiCondition()->VpiType() == vpiFuncCall &&
                            !feval_nested_result_dims_.empty() && v.size() > 0) {
                            fn_return_dims_ = feval_nested_result_dims_;
                            fn_return_eval_layout_ = true;
                        }
                    }
                    if (is_vhdl_source(rs) && vhdl_whole_string_formal(rs->VpiCondition()))
                        v = reverse_chars8(v);
                }
                local_vars[func_name] = v;
                func_returned_ = true;
                return v;
            }
            func_returned_ = true;
            return RTLIL::Const();
        }
    }

    return RTLIL::Const();
}

// Helper to evaluate operations with constant values
// Helper: evaluate a single operand in compile-time context
RTLIL::Const UhdmImporter::evaluate_single_operand(const any* operand,
                                                    const std::map<std::string, RTLIL::Const>& local_vars) {
    if (!operand) return RTLIL::Const();
    RTLIL::Const val;
    if (operand->VpiType() == vpiConstant) {
        const constant* c = any_cast<const constant*>(operand);
        RTLIL::SigSpec sig = import_constant(c);
        if (sig.is_fully_const()) {
            val = sig.as_const();
        }
    } else if (operand->VpiType() == vpiRefObj) {
        const ref_obj* ref = any_cast<const ref_obj*>(operand);
        std::string var_name = std::string(ref->VpiName());
        if (local_vars.count(var_name)) {
            val = local_vars.at(var_name);
        } else if (ref->Actual_group() &&
                   ref->Actual_group()->UhdmType() == uhdmenum_const) {
            // Enum constant (e.g. `return MuBi4Hi;`) — resolve its literal value.
            const enum_const* ec = any_cast<const enum_const*>(ref->Actual_group());
            int w = ec->VpiSize() > 0 ? ec->VpiSize() : 32;
            val = RTLIL::Const(parse_vpi_value_to_int(std::string(ec->VpiValue())), w);
        } else if (ref->Actual_group() && ref->Actual_group()->VpiType() == vpiParameter) {
            // Module parameter: prefer the module's already-imported (and
            // possibly re-derived) value — the UHDM parameter's VpiValue can
            // be a stale Surelog stamp (fpnew_cast_multi's SUPER_EXP_BITS
            // arrived as the garbage 0 inside `maximum(SUPER_EXP_BITS, ..)`
            // and INT_EXP_WIDTH folded to 9 instead of 12).
            const parameter* param = any_cast<const parameter*>(ref->Actual_group());
            // A PACKAGE parameter -- a generic of an instantiated VHDL
            // package (`package gp3 is new work.gp generic map (N => 3)`, read
            // as `p.scale(x)` / `p.TWICE` through an interface-package
            // generic) carries its value only in the package's
            // param_assign, which import_package already folded into
            // package_parameter_map.  Look there FIRST: the bare name may
            // also be a parameter of the module being imported (#2395).
            if (param && param->VpiParent() &&
                param->VpiParent()->UhdmType() == uhdmpackage) {
                std::string pkg = std::string(
                    any_cast<const package*>(param->VpiParent())->VpiDefName());
                if (pkg.rfind("work@", 0) == 0) pkg = pkg.substr(5);
                auto pit = package_parameter_map.find(pkg + "::" + std::string(param->VpiName()));
                if (pit != package_parameter_map.end() && pit->second.size() > 0)
                    return pit->second;
            }
            RTLIL::IdString vpid = uid(RTLIL::escape_id(var_name));
            if (module && module->parameter_default_values.count(vpid) &&
                module->parameter_default_values.at(vpid).size() > 0) {
                return module->parameter_default_values.at(vpid);
            }
            if (param && !param->VpiValue().empty()) {
                std::string val_str = std::string(param->VpiValue());
                size_t colon_pos = val_str.find(':');
                if (colon_pos != std::string::npos) {
                    std::string type_part = val_str.substr(0, colon_pos);
                    std::string value_part = val_str.substr(colon_pos + 1);
                    if (type_part == "HEX") {
                        val = RTLIL::Const::from_string(value_part);
                    } else if (type_part == "BIN") {
                        val = RTLIL::Const::from_string(value_part);
                    } else {
                        val = RTLIL::Const(std::stol(value_part), 32);
                    }
                }
            }
        } else if (module && !ref->Actual_group() &&
                   module->parameter_default_values.count(uid(RTLIL::escape_id(var_name))) &&
                   module->parameter_default_values.at(uid(RTLIL::escape_id(var_name))).size() > 0) {
            // A reference to a MODULE parameter from inside the function
            // body that Surelog left UNBOUND (no vpiActual): `for (int i =
            // 0; i < N; ++i)` in rggen_or_reducer's get_offset_list, where N
            // is the module's own parameter.  The condition folded to 0 and
            // the loop never ran.  The module's imported value is the
            // answer, exactly as for a bound parameter above.
            val = module->parameter_default_values.at(uid(RTLIL::escape_id(var_name)));
        } else {
            // not a local, not a constant: a SIGNAL -- this evaluation is
            // not a compile-time constant (tnoc error_check() reads its
            // interface port's flit with no arguments at all)
            { const_eval_hit_signal_ = true; uhdm_trace("    const-eval touched a signal (%s)\n", operand ? std::string(operand->VpiName()).c_str() : "?"); }
        }
    } else if (operand->VpiType() == vpiOperation) {
        const operation* sub_op = any_cast<const operation*>(operand);
        val = evaluate_operation_const(sub_op, local_vars);
    } else if (operand->VpiType() == vpiFuncCall) {
        const func_call* fc = any_cast<const func_call*>(operand);
        val = evaluate_recursive_function_call(fc, local_vars);
    } else if (operand->VpiType() == vpiBitSelect) {
        // `state[i]` read.  When the base is a flattened function-local
        // unpacked array_var, return the corresponding `element_width` bits.
        const bit_select* bs = any_cast<const bit_select*>(operand);
        std::string nm = std::string(bs->VpiName());
        // Same rule as the write gate: a registered element width > 1 is an
        // element READ, whatever the variable's kind (packed multi-dim bit_var).
        if ((((bs->Actual_group() &&
               bs->Actual_group()->UhdmType() == uhdmarray_var) ||
              array_local_unpacked_names.count(nm)) ||
             (array_local_element_widths.count(nm) &&
              array_local_element_widths.at(nm) > 1)) &&
            local_vars.count(nm) &&
            array_local_element_widths.count(nm)) {
            int idx = 0;
            if (bs->VpiIndex()) {
                RTLIL::Const idx_v = evaluate_single_operand(bs->VpiIndex(), local_vars);
                idx = idx_v.as_int();
            }
            int elem_w = array_local_element_widths.at(nm);
            const RTLIL::Const& target = local_vars.at(nm);
            std::vector<RTLIL::State> bits;
            int slot = array_local_slot(nm, idx);
            for (int b = 0; b < elem_w; b++) {
                int src = slot < 0 ? -1 : slot * elem_w + b;
                bits.push_back((src >= 0 && src < target.size()) ? target[src] : RTLIL::Sx);
            }
            val = RTLIL::Const(bits);
        } else if (bs->VpiIndex() && local_vars.count(nm) &&
                   array_local_element_widths.count(nm)) {
            // `result[i]` on a packed multi-dim local: return the whole
            // inner_w-bit element, not a single bit (BitSelectPartSelectInFunction).
            RTLIL::Const idx_v = evaluate_single_operand(bs->VpiIndex(), local_vars);
            int idx = idx_v.as_int();
            int elem_w = array_local_element_widths.at(nm);
            const RTLIL::Const& target = local_vars.at(nm);
            std::vector<RTLIL::State> bits;
            for (int b = 0; b < elem_w; b++) {
                int src = idx * elem_w + b;
                bits.push_back((src >= 0 && src < target.size()) ? target[src] : RTLIL::Sx);
            }
            val = RTLIL::Const(bits);
        } else if (bs->VpiIndex() && local_vars.count(nm)) {
            // Plain bit_select on a non-array local var.  SV index → RTLIL bit
            // must honour the declared range: for an ASCENDING `[0:N-1]`
            // (fpnew_pkg's fmt_logic_t) SV index 0 is the LEFTMOST bit, i.e.
            // RTLIL bit N-1 — direct `target[idx]` silently reversed the
            // vector (cfg[FP32] read the FP16ALT bit).
            RTLIL::Const idx_v = evaluate_single_operand(bs->VpiIndex(), local_vars);
            int idx = idx_v.as_int();
            const RTLIL::Const& target = local_vars.at(nm);
            const UHDM::ref_typespec* rt = nullptr;
            if (auto e = dynamic_cast<const UHDM::expr*>(bs->Actual_group()))
                rt = e->Typespec();
            else if (auto io = dynamic_cast<const UHDM::io_decl*>(bs->Actual_group()))
                rt = io->Typespec();
            int sel_w = 1;
            // An UNCONSTRAINED vector formal takes the range its actual gave
            // it (vhdl_local_ranges_, #2360): `p(i)` with p bound to the
            // literal "1101" is `0 to 3`, so p(0) is the MSB.  Its type has
            // no range, and the index was taken as a bit number.
            bool range_done = false;
            if (auto vr = vhdl_local_ranges_.find(nm); vr != vhdl_local_ranges_.end() &&
                (int)target.size() == std::abs(vr->second.first - vr->second.second) + 1 &&
                (!rt || !rt->Actual_typespec() || is_unconstrained_vector_ts(rt->Actual_typespec()))) {
                int l = vr->second.first, r = vr->second.second;
                idx = (l <= r) ? (r - idx) : (idx - r);
                range_done = true;
            }
            if (const UHDM::any* a = (rt && !range_done) ? rt->Actual_typespec() : nullptr) {
                // A constrained VHDL string LOCAL (`v : string(1 to 3)`) is
                // kept as a literal lays it out, its LEFT character at the
                // MSB: `v(i)` is a character, 8 bits (nvc issue852).
                if (auto sts = dynamic_cast<const UHDM::string_typespec*>(a);
                    sts && sts->Ranges() && sts->Ranges()->size() == 1 &&
                    sts->Ranges()->at(0)->Left_expr() && sts->Ranges()->at(0)->Right_expr()) {
                    auto r0 = sts->Ranges()->at(0);
                    int l = evaluate_single_operand(r0->Left_expr(), local_vars).as_int();
                    int r = evaluate_single_operand(r0->Right_expr(), local_vars).as_int();
                    if ((std::abs(l - r) + 1) * 8 == target.size()) {
                        idx = (l <= r ? r - idx : idx - r) * 8;
                        sel_w = 8;
                    }
                } else if (a->UhdmType() == uhdmlogic_typespec) {
                    auto lt = any_cast<const UHDM::logic_typespec*>(a);
                    if (lt->Ranges() && lt->Ranges()->size() == 1) {
                        auto r0 = lt->Ranges()->at(0);
                        if (r0->Left_expr() && r0->Right_expr()) {
                            int l = evaluate_single_operand(r0->Left_expr(), local_vars).as_int();
                            int r = evaluate_single_operand(r0->Right_expr(), local_vars).as_int();
                            if (l <= r)      // ascending [l:r]: SV idx → bit r-idx
                                idx = r - idx;
                            else             // descending [l:r]: SV idx → bit idx-r
                                idx = idx - r;
                        }
                    }
                }
            }
            if (sel_w > 1) {
                if (idx >= 0 && idx + sel_w <= target.size())
                    val = target.extract(idx, sel_w);
            } else if (idx >= 0 && idx < target.size())
                val = RTLIL::Const(std::vector<RTLIL::State>{target[idx]});
        } else if (bs->VpiIndex() && bs->Actual_group() &&
                   bs->Actual_group()->VpiType() == vpiParameter) {
            // `X[idx]` where X is a module/scope-level UNPACKED parameter array
            // (`parameter int X[1:0] = '{0,1}`).  Not in local_vars — resolve
            // the element from the parameter's array-literal value, mapping the
            // index to the operand position via the parameter's range so a
            // `[1:0]` (descending) literal `'{a,b}` gives X[1]=a, X[0]=b
            // (FunctionParam / SelectGivenBySelectOnParameterInFunction).
            const parameter* param = any_cast<const parameter*>(bs->Actual_group());
            // The array-literal value lives in Expr() or — for Surelog's usual
            // representation — in the parent param_assign's Rhs().
            const expr* val_expr = param ? param->Expr() : nullptr;
            // Function-local localparam: value is in the parent param_assign.
            if (param && !val_expr && param->VpiParent() &&
                param->VpiParent()->UhdmType() == uhdmparam_assign) {
                auto pa = any_cast<const param_assign*>(param->VpiParent());
                if (pa && pa->Rhs())
                    val_expr = any_cast<const expr*>(pa->Rhs());
            }
            // Module/scope-level parameter: the array-literal value lives in the
            // enclosing module_inst's Param_assigns(), keyed by the param name.
            if (param && !val_expr && param->VpiParent() &&
                param->VpiParent()->UhdmType() == uhdmmodule_inst) {
                auto mod = any_cast<const module_inst*>(param->VpiParent());
                if (mod && mod->Param_assigns()) {
                    for (auto pa : *mod->Param_assigns()) {
                        if (pa->Lhs() &&
                            std::string(pa->Lhs()->VpiName()) == nm && pa->Rhs()) {
                            val_expr = any_cast<const expr*>(pa->Rhs());
                            break;
                        }
                    }
                }
            }
            // A VHDL PACKAGE constant (`constant PARITY_POLYNOMIALS : t_parity :=
            // (121, 91)`, GhdlGna issue301, #2427): its value is on the
            // package's Param_assigns.  Unfound, `to_unsigned(PP(j), n)` read
            // X and the table built from it was no constant.
            if (param && !val_expr && is_vhdl_source(bs) && param->VpiParent() &&
                param->VpiParent()->UhdmType() == uhdmpackage) {
                auto pkg = any_cast<const UHDM::package*>(param->VpiParent());
                if (pkg->Param_assigns())
                    for (auto pa : *pkg->Param_assigns())
                        if (pa->Lhs() && (pa->Lhs() == param || std::string(pa->Lhs()->VpiName()) == nm) &&
                            pa->Rhs()) {
                            val_expr = any_cast<const expr*>(pa->Rhs());
                            break;
                        }
            }
            if (val_expr && val_expr->VpiType() == vpiOperation) {
                const operation* arr = any_cast<const operation*>(val_expr);
                RTLIL::Const idx_v = evaluate_single_operand(bs->VpiIndex(), local_vars);
                int idx = idx_v.as_int();
                // Map idx → operand position via the parameter's declared range:
                // `'{a,b}` to `[1:0]` fills X[1]=a, X[0]=b.  The range is on the
                // parameter's Left_range/Right_range (Ranges() is empty here).
                int left = idx, right = idx;
                const UHDM::range* r0 = nullptr;
                // The unpacked dimension `[1:0]` lives on the parameter's
                // array_typespec, not on its packed Left_range/Ranges.
                if (param->Typespec() && param->Typespec()->Actual_typespec()) {
                    auto ats = param->Typespec()->Actual_typespec();
                    if (ats->UhdmType() == uhdmarray_typespec) {
                        auto at = any_cast<const UHDM::array_typespec*>(ats);
                        if (at->Ranges() && !at->Ranges()->empty())
                            r0 = at->Ranges()->at(0);
                    }
                }
                if (!r0 && param->Ranges() && !param->Ranges()->empty())
                    r0 = param->Ranges()->at(0);
                if (r0 && r0->Left_expr() && r0->Right_expr()) {
                    left = evaluate_single_operand(r0->Left_expr(), local_vars).as_int();
                    right = evaluate_single_operand(r0->Right_expr(), local_vars).as_int();
                } else if (param->Left_range() && param->Right_range()) {
                    left = evaluate_single_operand(param->Left_range(), local_vars).as_int();
                    right = evaluate_single_operand(param->Right_range(), local_vars).as_int();
                }
                if (arr->Operands()) {
                    // Surelog stores assignment-pattern operands in ASCENDING
                    // index order (operand[0] = X[low]), independent of whether
                    // the range is declared `[1:0]` or `[0:1]`.
                    int k = idx - std::min(left, right);
                    // A VHDL POSITIONAL aggregate keeps the source order: its
                    // first operand is the LEFT element, X(1) of `(121, 91)`
                    // on `(1 downto 0)` (#2427).
                    if (is_vhdl_source(bs) && left > right && !arr->Operands()->empty() &&
                        (*arr->Operands())[0]->UhdmType() != uhdmtagged_pattern &&
                        (int)arr->Operands()->size() == left - right + 1)
                        k = left - idx;
                    if (k >= 0 && k < (int)arr->Operands()->size())
                        val = evaluate_single_operand((*arr->Operands())[k], local_vars);
                }
            }
            // `P[j]` over a PACKED parameter (`parameter logic [W-1:0] P =
            // 31'h10000001`, or an untyped one): one bit of its value.  Only
            // the unpacked array literal was handled above, so the bit read
            // as 0 and verilog-ethernet's lfsr_mask() -- `if (LFSR_POLY[j])`
            // in its Fibonacci loop -- dropped every tap (wireguard-fpga
            // lfsr, 298 diverging co-sim cycles).  The value is the one the
            // whole-parameter read uses (vpiRefObj above).
            bool unpacked_param = false;
            if (param && param->Typespec() && param->Typespec()->Actual_typespec() &&
                param->Typespec()->Actual_typespec()->UhdmType() == uhdmarray_typespec)
                unpacked_param = true;
            if (param && val.size() == 0 && !unpacked_param) {
                RTLIL::Const whole;
                RTLIL::IdString vpid = uid(RTLIL::escape_id(nm));
                if (module && module->parameter_default_values.count(vpid) &&
                    module->parameter_default_values.at(vpid).size() > 0)
                    whole = module->parameter_default_values.at(vpid);
                else if (!param->VpiValue().empty()) {
                    std::string vs = std::string(param->VpiValue());
                    size_t cp = vs.find(':');
                    if (cp != std::string::npos) {
                        std::string ty = vs.substr(0, cp), vv = vs.substr(cp + 1);
                        if (ty == "BIN")
                            whole = RTLIL::Const::from_string(vv);
                        else if (ty == "HEX") {
                            std::string bits;
                            for (char ch : vv) {
                                int d = isdigit((unsigned char)ch) ? ch - '0'
                                      : (tolower((unsigned char)ch) - 'a' + 10);
                                for (int b = 3; b >= 0; b--)
                                    bits += ((d >> b) & 1) ? '1' : '0';
                            }
                            whole = RTLIL::Const::from_string(bits);
                        } else {
                            try { whole = RTLIL::Const((int64_t)std::stoll(vv), 64); }
                            catch (...) {}
                        }
                    }
                }
                if (whole.size() > 0) {
                    int idx = evaluate_single_operand(bs->VpiIndex(), local_vars).as_int();
                    // SV index -> RTLIL bit through the packed range.
                    const UHDM::range* pr = nullptr;
                    if (param->Ranges() && !param->Ranges()->empty())
                        pr = param->Ranges()->at(0);
                    else if (param->Typespec() && param->Typespec()->Actual_typespec() &&
                             param->Typespec()->Actual_typespec()->UhdmType() == uhdmlogic_typespec) {
                        auto lt = any_cast<const UHDM::logic_typespec*>(
                            param->Typespec()->Actual_typespec());
                        if (lt->Ranges() && lt->Ranges()->size() == 1)
                            pr = lt->Ranges()->at(0);
                    }
                    if (pr && pr->Left_expr() && pr->Right_expr()) {
                        int l = evaluate_single_operand(pr->Left_expr(), local_vars).as_int();
                        int r = evaluate_single_operand(pr->Right_expr(), local_vars).as_int();
                        idx = (l <= r) ? r - idx : idx - r;
                    }
                    if (idx >= 0 && idx < whole.size())
                        val = RTLIL::Const(std::vector<RTLIL::State>{whole[idx]});
                    else
                        val = RTLIL::Const(RTLIL::State::Sx, 1);
                }
            }
        } else if (!local_vars.count(nm) &&
                   !(bs->Actual_group() && bs->Actual_group()->VpiType() == vpiParameter) &&
                   !(module && module->parameter_default_values.count(uid(RTLIL::escape_id(nm))))) {
            // A bit of a SIGNAL (`f = a[k]` over a module port): not a
            // compile-time constant.  Without this the call folded to 0 on
            // constant arguments (YosysHQ/yosys#6549's base_ref read every
            // bit of `a` as 0).
            const_eval_hit_signal_ = true;
            uhdm_trace("    const-eval touched a signal (%s)\n", nm.c_str());
        }
    } else if (operand->VpiType() == vpiVarSelect) {
        // `state[i][j]` read on a flattened function-local array_var.
        const var_select* vs = any_cast<const var_select*>(operand);
        std::string nm = std::string(vs->VpiName());
        if (is_vhdl_source(vs) && vhdl_local_array_of_arrays_2idx(vs))
            log_error("%s: '%s(..)(..)' reads an element of an element of a VHDL array of arrays in a "
                      "function evaluated at compile time, which is not supported yet (#2320)\n",
                      get_src_attribute(vs).c_str(), nm.c_str());
        std::vector<int> nd_idx;
        int nd_flat = 0;
        bool nd_hit = false;
        int aoa_off = 0, aoa_w = 0;
        const bool aoa_hit = vhdl_local_aoa_vector_select(vs, local_vars, aoa_off, aoa_w);
        if (aoa_hit) {
            const RTLIL::Const& target = local_vars.at(nm);
            std::vector<RTLIL::State> bits;
            for (int b = 0; b < aoa_w; b++) {
                int src = aoa_off + b;
                bits.push_back((src >= 0 && src < target.size()) ? target[src] : RTLIL::Sx);
            }
            val = RTLIL::Const(bits);
        } else if (array_local_unpacked_dims.count(nm) && local_vars.count(nm) && vs->Exprs()) {
            auto& dims = array_local_unpacked_dims.at(nm);
            if (vs->Exprs()->size() == dims.size()) {
                for (auto e : *vs->Exprs())
                    nd_idx.push_back(evaluate_single_operand(e, local_vars).as_int());
                nd_hit = flat_unpacked_index(dims, nd_idx, nd_flat);
            }
        }
        if (aoa_hit) {
            // read above
        } else if (nd_hit) {
            // `p[r][i]` read on a multi-dim unpacked local: the whole
            // element at the flat element index.
            int elem_w = array_local_element_widths.at(nm);
            const RTLIL::Const& target = local_vars.at(nm);
            std::vector<RTLIL::State> bits;
            for (int b = 0; b < elem_w; b++) {
                int src = nd_flat * elem_w + b;
                bits.push_back((src >= 0 && src < target.size()) ? target[src] : RTLIL::Sx);
            }
            val = RTLIL::Const(bits);
        } else if (((vs->Actual_group() &&
                     vs->Actual_group()->UhdmType() == uhdmarray_var) ||
                    array_local_unpacked_names.count(nm)) &&
            local_vars.count(nm) &&
            array_local_element_widths.count(nm) &&
            vs->Exprs() && vs->Exprs()->size() == 2) {
            RTLIL::Const i0 = evaluate_single_operand((*vs->Exprs())[0], local_vars);
            RTLIL::Const i1 = evaluate_single_operand((*vs->Exprs())[1], local_vars);
            int elem_w = array_local_element_widths.at(nm);
            int src = i0.as_int() * elem_w + i1.as_int();
            const RTLIL::Const& target = local_vars.at(nm);
            if (src >= 0 && src < target.size())
                val = RTLIL::Const(std::vector<RTLIL::State>{target[src]});
        } else if (local_vars.count(nm) && vs->Exprs() &&
                   vs->Exprs()->size() == 2 && vs->Actual_group()) {
            // `c[i][j]` on a PACKED function-local 2D array
            // (`logic [4:0][1:0] c`): c[i][j] is bit (i*inner_w + j) of the flat
            // value.  inner_w comes from the second range / Elem_typespec of the
            // var's logic_typespec (SelectGivenBySelectOnParameterInFunction).
            int inner_w = 0;
            const UHDM::ref_typespec* rt = nullptr;
            if (auto e = dynamic_cast<const UHDM::expr*>(vs->Actual_group()))
                rt = e->Typespec();
            else if (auto io = dynamic_cast<const UHDM::io_decl*>(vs->Actual_group()))
                rt = io->Typespec();   // function parameter (`state[0][1:0]`)
            const UHDM::any* a = rt ? rt->Actual_typespec() : nullptr;
            if (a && a->UhdmType() == uhdmlogic_typespec) {
                auto lt = any_cast<const UHDM::logic_typespec*>(a);
                if (lt->Ranges() && lt->Ranges()->size() >= 2) {
                    auto ri = lt->Ranges()->at(lt->Ranges()->size() - 1);
                    if (ri->Left_expr() && ri->Right_expr()) {
                        int l = evaluate_single_operand(ri->Left_expr(), local_vars).as_int();
                        int r = evaluate_single_operand(ri->Right_expr(), local_vars).as_int();
                        inner_w = std::abs(l - r) + 1;
                    }
                } else if (lt->Elem_typespec() && lt->Elem_typespec()->Actual_typespec()) {
                    inner_w = get_width_from_typespec(
                        lt->Elem_typespec()->Actual_typespec(), current_instance);
                }
            }
            if (inner_w > 0) {
                RTLIL::Const i0 = evaluate_single_operand((*vs->Exprs())[0], local_vars);
                int base = i0.as_int() * inner_w;
                const RTLIL::Const& target = local_vars.at(nm);
                const UHDM::any* e1 = (*vs->Exprs())[1];
                if (e1->VpiType() == vpiPartSelect) {
                    // `state[i][hi:lo]` — a part-select WITHIN element i.
                    auto ps = any_cast<const part_select*>(e1);
                    int l = evaluate_single_operand(any_cast<const expr*>(ps->Left_range()), local_vars).as_int();
                    int r = evaluate_single_operand(any_cast<const expr*>(ps->Right_range()), local_vars).as_int();
                    int lo = std::min(l, r), hi = std::max(l, r);
                    std::vector<RTLIL::State> bits;
                    for (int b = lo; b <= hi; b++) {
                        int src = base + b;
                        bits.push_back((src >= 0 && src < target.size()) ? target[src] : RTLIL::Sx);
                    }
                    val = RTLIL::Const(bits);
                } else {
                    RTLIL::Const i1 = evaluate_single_operand(e1, local_vars);
                    int src = base + i1.as_int();
                    if (src >= 0 && src < target.size())
                        val = RTLIL::Const(std::vector<RTLIL::State>{target[src]});
                }
            }
        }
        if (!local_vars.count(nm) &&
            !(vs->Actual_group() && vs->Actual_group()->VpiType() == vpiParameter) &&
            !(module && module->parameter_default_values.count(uid(RTLIL::escape_id(nm))))) {
            const_eval_hit_signal_ = true;   // a select of a SIGNAL (see vpiBitSelect)
            uhdm_trace("    const-eval touched a signal (%s)\n", nm.c_str());
        }
    } else if (operand->VpiType() == vpiPartSelect) {
        // `out[4:0]` read on a function-local var — extract the bit range from
        // the tracked constant (needed for `wrap = out[4:0]` in rotate's
        // compile-time index function).  Without this the part-select returns 0.
        const part_select* ps = any_cast<const part_select*>(operand);
        std::string nm = std::string(ps->VpiName());
        if (local_vars.count(nm) && ps->Left_range() && ps->Right_range()) {
            RTLIL::Const lv = evaluate_single_operand(
                any_cast<const expr*>(ps->Left_range()), local_vars);
            RTLIL::Const rv = evaluate_single_operand(
                any_cast<const expr*>(ps->Right_range()), local_vars);
            int lo = std::min(lv.as_int(), rv.as_int());
            int hi = std::max(lv.as_int(), rv.as_int());
            const RTLIL::Const& target = local_vars.at(nm);
            // Map the select through the local's DECLARED range: the indices
            // are the declaration's, not bit positions.  OpenTitan's
            // i3c_timing_pkg keeps an 'n.1' fixed-point cycle count in
            // `logic [TmCycW-1:-1] cnt` and returns `cnt[TmCycW-1:0]`, the
            // integer part -- bits 1.. of the constant, not 0.. (read as raw
            // bits, i3c_ctrl_req_gen's tcas_d2 timing came out 1 instead of 0).
            int dli = 0, dri = 0; bool have_decl = false;
            if (auto ag = ps->Actual_group()) {
                const UHDM::ref_typespec* rts = nullptr;
                if (auto v = dynamic_cast<const UHDM::variables*>(ag)) rts = v->Typespec();
                const UHDM::typespec* at = rts ? rts->Actual_typespec() : nullptr;
                const UHDM::VectorOfrange* rgs = nullptr;
                if (auto lt = dynamic_cast<const UHDM::logic_typespec*>(at))
                    if (!lt->Elem_typespec()) rgs = lt->Ranges();
                if (rgs && rgs->size() == 1) {
                    // The bounds are module-level constants (`[TmCycW-1:-1]`,
                    // a package localparam), which the local-variable
                    // evaluator does not know: fold them as the importer does.
                    auto r0 = (*rgs)[0];
                    bool saved_fcf = force_const_fold;
                    force_const_fold = true;
                    RTLIL::SigSpec dl = import_expression(any_cast<const expr*>(r0->Left_expr()));
                    RTLIL::SigSpec dr = import_expression(any_cast<const expr*>(r0->Right_expr()));
                    force_const_fold = saved_fcf;
                    if (dl.is_fully_const() && dr.is_fully_const()) {
                        dli = dl.as_const().as_int(); dri = dr.as_const().as_int();
                        have_decl = (std::abs(dli - dri) + 1 == target.size()) &&
                                    std::min(dli, dri) != 0;
                    }
                }
            }
            std::vector<RTLIL::State> bits;
            for (int b = lo; b <= hi; b++) {
                int pos = b;
                if (have_decl)
                    pos = (dli >= dri) ? (b - std::min(dli, dri))   // descending [hi:lo]
                                       : (std::max(dli, dri) - b);  // ascending  [lo:hi]
                bits.push_back((pos >= 0 && pos < target.size()) ? target[pos] : RTLIL::S0);
            }
            val = RTLIL::Const(bits);
        }
        if (!local_vars.count(nm) &&
            !(ps->Actual_group() && ps->Actual_group()->VpiType() == vpiParameter) &&
            !(module && module->parameter_default_values.count(uid(RTLIL::escape_id(nm))))) {
            const_eval_hit_signal_ = true;   // a select of a SIGNAL (see vpiBitSelect)
            uhdm_trace("    const-eval touched a signal (%s)\n", nm.c_str());
        }
    } else if (operand->VpiType() == vpiHierPath) {
        // Struct-member read of a local variable in a compile-time expression:
        // `op.imm_11_0` where `op` is a function argument bound in local_vars
        // (RISC-V decoder immediate functions).  Extract the member bits from
        // the base struct constant using the base variable's struct typespec.
        const hier_path* hp = any_cast<const hier_path*>(operand);
        // `CoproInstr[i].resp.accept`: an element of a PARAMETER that is an
        // unpacked array of structs, read while this loop is being unrolled.
        // The base is not a local variable, so the struct-member path below
        // does not apply and the read used to fall through as zero -- which is
        // how the cvxif decoders silently decoded every instruction as "not
        // mine".  The index is a loop variable, already known here, so hand it
        // to the shared resolver rather than re-importing it.
        if (hp && hp->Path_elems() && hp->Path_elems()->size() >= 2 &&
            (*hp->Path_elems())[0]->UhdmType() == uhdmbit_select) {
            auto& pe0 = *hp->Path_elems();
            std::vector<std::string> fields;
            for (size_t i = 1; i < pe0.size(); i++) {
                if (pe0[i]->UhdmType() != uhdmref_obj) { fields.clear(); break; }
                fields.push_back(std::string(pe0[i]->VpiName()));
            }
            const bit_select* pbs = any_cast<const bit_select*>(pe0[0]);
            if (!fields.empty() && pbs && pbs->VpiIndex()) {
                RTLIL::Const iv = evaluate_single_operand(pbs->VpiIndex(), local_vars);
                if (iv.size() > 0) {
                    RTLIL::SigSpec idx(iv);
                    RTLIL::SigSpec r = import_param_array_elem_field(
                        pbs, fields, nullptr, nullptr, &idx);
                    if (r.size() > 0 && r.is_fully_const())
                        return r.as_const();
                }
                // not a parameter array: an interface-array element's member
                // (`flit_if[1].flit[0].data`) -- a SIGNAL
                { const_eval_hit_signal_ = true; uhdm_trace("    const-eval touched a signal (%s)\n", operand ? std::string(operand->VpiName()).c_str() : "?"); }
            }
        }
        if (hp && hp->Path_elems() && hp->Path_elems()->size() >= 2) {
            auto& pe = *hp->Path_elems();
            std::string base = std::string(pe[0]->VpiName());
            if (!local_vars.count(base)) { const_eval_hit_signal_ = true; uhdm_trace("    const-eval touched a signal (%s)\n", operand ? std::string(operand->VpiName()).c_str() : "?"); }
            if (local_vars.count(base)) {
                const typespec* ts = nullptr;
                if (auto r0 = dynamic_cast<const ref_obj*>(pe[0]))
                    if (auto ag = r0->Actual_group()) {
                        const ref_typespec* rt = nullptr;
                        if (auto sv = dynamic_cast<const UHDM::struct_var*>(ag)) rt = sv->Typespec();
                        else if (auto lv = dynamic_cast<const UHDM::logic_var*>(ag)) rt = lv->Typespec();
                        else if (auto io = dynamic_cast<const UHDM::io_decl*>(ag)) rt = io->Typespec();
                        if (rt) ts = rt->Actual_typespec();
                    }
                std::string mpath;
                for (size_t i = 1; i < pe.size(); i++) {
                    if (i > 1) mpath += ".";
                    mpath += std::string(pe[i]->VpiName());
                }
                int off = 0, w = 0;
                bool rec_local = false;
                if (auto r0 = dynamic_cast<const ref_obj*>(pe[0]))
                    rec_local = r0->Actual_group() &&
                        vhdl_record_local_field(r0->Actual_group(), mpath, off, w);
                if ((rec_local || (ts && calculate_struct_member_offset(ts, mpath, nullptr, off, w))) && w > 0) {
                    const RTLIL::Const& bc = local_vars.at(base);
                    std::vector<RTLIL::State> bits;
                    for (int b = 0; b < w; b++)
                        bits.push_back((off + b >= 0 && off + b < bc.size())
                                           ? bc[off + b] : RTLIL::State::S0);
                    val = RTLIL::Const(bits);
                }
            }
        }
    } else if (auto at = dynamic_cast<const UHDM::attribute_name*>(operand);
               at && std::string_view(at->VpiName()) == "image" && at->Arguments() &&
               at->Arguments()->size() == 1 && is_vhdl_source(at)) {
        // `T'image(x)` of an enumeration value inside a compile-time
        // evaluation (`return state_t'image(x)` with x bound to IDLE,
        // #2358): the literal's name.  Unsupported, it read 0, silently.
        RTLIL::Const a = evaluate_single_operand((*at->Arguments())[0], local_vars);
        std::string img;
        // ... and of an INTEGER (`return integer'image(x)`, #2385): its
        // decimal digits, as import_expression lays out a static one.
        const UHDM::any* pts = at->Prefix();
        if (auto rt = dynamic_cast<const UHDM::ref_typespec*>(pts)) pts = rt->Actual_typespec();
        bool int_prefix = pts && (pts->UhdmType() == uhdmint_typespec || pts->UhdmType() == uhdminteger_typespec);
        if (a.size() > 0 && a.is_fully_def() && int_prefix) {
            int64_t iv = a.size() <= 32 ? a.as_int((a.flags & RTLIL::CONST_FLAG_SIGNED) != 0) : const_as_int64(a);
            val = RTLIL::Const(std::to_string(iv));
        } else if (a.size() > 0 && a.is_fully_def() && vhdl_enum_image_of(at, const_as_int64(a), img))
            val = RTLIL::Const(img);
        else
            // real'image, time'image, character'image: not modelled.  Read
            // as 0, `get_string('F') = "'F'"` was a silent FALSE (#2385).
            feval_unsupported_ = feval_image_unmodelled_ = true;
    } else if (auto at = dynamic_cast<const UHDM::attribute_name*>(operand)) {
        // 'length / 'left / 'right / 'high / 'low of a VHDL function local
        // or formal (numeric_std's `for I in 0 to RESULT'LEFT`): its range
        // as declared, else W-1 downto 0 -- numeric_std normalises its
        // arguments that way.  Unsupported, every such loop ran once and
        // to_unsigned computed only bit 0 (#2124).
        auto pr = dynamic_cast<const UHDM::ref_obj*>(at->Prefix());
        std::string a(at->VpiName());
        // T'pos(x) / T'val(n) (#2375): as import_attribute_name -- an
        // enumeration literal, a character and an integer are each their own
        // position, so 'pos widens x to an integer and 'val narrows n to T's
        // width.  Unsupported here, `character'pos(ch)` in a function folded
        // at compile time read x.
        if ((a == "pos" || a == "val") && at->Arguments() && at->Arguments()->size() == 1) {
            RTLIL::Const xv = evaluate_single_operand((*at->Arguments())[0], local_vars);
            if (xv.size() > 0 && xv.is_fully_def()) {
                const UHDM::any* pts = at->Prefix();
                if (auto rt = dynamic_cast<const UHDM::ref_typespec*>(pts)) pts = rt->Actual_typespec();
                bool int_prefix = pts && (pts->UhdmType() == uhdmint_typespec ||
                                          pts->UhdmType() == uhdminteger_typespec);
                if (a == "pos") {
                    bool sgn = int_prefix && (xv.flags & RTLIL::CONST_FLAG_SIGNED);
                    std::vector<RTLIL::State> bits(xv.begin(), xv.end());
                    RTLIL::State fill = sgn && !bits.empty() ? bits.back() : RTLIL::State::S0;
                    bits.resize(kVhdlIntegerWidth, fill);
                    val = RTLIL::Const(bits);
                    val.flags |= RTLIL::CONST_FLAG_SIGNED;
                } else {
                    int w = 0;
                    if (auto ts = dynamic_cast<const UHDM::typespec*>(pts)) w = get_width_from_typespec(ts, current_instance);
                    std::vector<RTLIL::State> bits(xv.begin(), xv.end());
                    if (w > 0) bits.resize(w, RTLIL::State::S0);
                    val = RTLIL::Const(bits);
                }
                return val;
            }
        }
        // A record FIELD prefix (`r.f'range`, #2207): the field type's static
        // range.  Unsupported, `for i in r.f'range` did not run.
        int hl = 0, hr = 0;
        if (at->Prefix() && at->Prefix()->UhdmType() == uhdmhier_path &&
            (a == "length" || a == "left" || a == "right" || a == "high" || a == "low" || a == "ascending") &&
            attribute_prefix_range(at->Prefix(), hl, hr)) {
            const bool hasc = attribute_prefix_dir_ ? attribute_prefix_dir_ > 0 : hl < hr;
            const bool hnull = attribute_prefix_dir_ && (hasc ? hl > hr : hl < hr);
            int64_t v = a == "length" ? (hnull ? 0 : std::abs(hl - hr) + 1) : a == "left" ? hl : a == "right" ? hr
                      : a == "high" ? (hasc ? hr : hl) : a == "ascending" ? (hasc ? 1 : 0) : (hasc ? hl : hr);
            RTLIL::Const c(0, kVhdlIntegerWidth);
            for (int i = 0; i < kVhdlIntegerWidth; i++)
                c.set(i, ((uint64_t)v >> i) & 1 ? RTLIL::State::S1 : RTLIL::State::S0);
            c.flags |= RTLIL::CONST_FLAG_SIGNED;
            val = c;
        } else
        if (pr && pr->UhdmType() == uhdmbit_select && vhdl_local_elem_ranges_.count(std::string(pr->VpiName()))) {
            // `m(i)'length` of an unconstrained-array formal: the ELEMENT's
            // range (#2402), not m's own.
            auto er = vhdl_local_elem_ranges_.at(std::string(pr->VpiName()));
            int64_t l = er.first, r = er.second, v = 0;
            bool ok = true;
            if (a == "length") v = l >= r ? l - r + 1 : r - l + 1;
            else if (a == "left") v = l;
            else if (a == "right") v = r;
            else if (a == "high") v = std::max(l, r);
            else if (a == "low") v = std::min(l, r);
            else if (a == "ascending") v = l < r ? 1 : 0;
            else ok = false;
            if (ok) {
                RTLIL::Const c(0, kVhdlIntegerWidth);
                for (int i = 0; i < kVhdlIntegerWidth; i++)
                    c.set(i, ((uint64_t)v >> i) & 1 ? RTLIL::State::S1 : RTLIL::State::S0);
                c.flags |= RTLIL::CONST_FLAG_SIGNED;
                val = c;
            }
        } else
        if (pr && local_vars.count(std::string(pr->VpiName()))) {
            std::string pn(pr->VpiName());
            int64_t w = local_vars.at(pn).size();
            auto dw = local_declared_widths.find(pn);
            if (dw != local_declared_widths.end() && dw->second > 0) w = dw->second;
            int64_t l = w - 1, r = 0;
            auto rg = vhdl_local_ranges_.find(pn);
            if (rg != vhdl_local_ranges_.end()) { l = rg->second.first; r = rg->second.second; }
            int64_t v = 0;
            bool ok = true;
            // #2420: the recorded range must agree with the value's width: a
            // NULL-range actual (`ta(apple downto banana)`) arrives as one
            // element's worth of bits with the range (apple, banana), whose
            // 'length then read 2, not 0 (nvc null3).  Disagreeing, the
            // attribute is not known and the fold gives up.
            if (rg != vhdl_local_ranges_.end() && !vhdl_local_null_.count(pn) && is_vhdl_source(at))
                if (const ref_typespec* agt = [&]() -> const ref_typespec* {
                        auto ro = dynamic_cast<const ref_obj*>(pr);
                        const any* ag = ro ? ro->Actual_group() : nullptr;
                        if (auto io = dynamic_cast<const io_decl*>(ag)) return io->Typespec();
                        if (auto ve = dynamic_cast<const expr*>(ag)) return ve->Typespec();
                        return nullptr;
                    }())
                    if (auto fat = dynamic_cast<const array_typespec*>(agt->Actual_typespec());
                        fat && fat->Elem_typespec() && fat->Elem_typespec()->Actual_typespec() &&
                        // an unconstrained element (`array (natural range <>)
                        // of bit_vector`) measures one bit: no width to check
                        !is_unconstrained_vector_ts(fat->Elem_typespec()->Actual_typespec()) &&
                        !(dynamic_cast<const array_typespec*>(fat->Elem_typespec()->Actual_typespec()) &&
                          (!dynamic_cast<const array_typespec*>(fat->Elem_typespec()->Actual_typespec())->Ranges() ||
                           dynamic_cast<const array_typespec*>(fat->Elem_typespec()->Actual_typespec())->Ranges()->empty()))) {
                        const int ew = get_width_from_typespec(fat->Elem_typespec()->Actual_typespec(), current_instance);
                        const int64_t cnt = l >= r ? l - r + 1 : r - l + 1;
                        if (ew > 0 && cnt * ew != (int64_t)local_vars.at(pn).size()) {
                            log_warning("compile-time evaluation: the range of '%s' (%lld elements) disagrees "
                                        "with its %d-bit value; its '%s is not known (#2424)\n", pn.c_str(),
                                        (long long)cnt, local_vars.at(pn).size(), a.c_str());
                            feval_unsupported_ = true;
                            ok = false;
                        }
                    }
            if (!ok) {}
            else if (a == "length") v = vhdl_local_null_.count(pn) ? 0 : l >= r ? l - r + 1 : r - l + 1;
            else if (a == "left") v = l;
            else if (a == "right") v = r;
            else if (a == "high") v = std::max(l, r);
            else if (a == "low") v = std::min(l, r);
            // `for i in s'range` arrives as `i += s'ascending ? 1 : -1`:
            // unknown here it was false, and the loop over an ascending
            // range ran once, downwards (#2278).
            else if (a == "ascending") v = l < r ? 1 : 0;
            else ok = false;
            if (ok) {
                RTLIL::Const c(0, kVhdlIntegerWidth);
                for (int i = 0; i < kVhdlIntegerWidth; i++)
                    c.set(i, ((uint64_t)v >> i) & 1 ? RTLIL::State::S1 : RTLIL::State::S0);
                c.flags |= RTLIL::CONST_FLAG_SIGNED;
                val = c;
            }
        }
    } else if (operand->VpiType() == vpiSysFuncCall) {
        // `$signed(x)` / `$unsigned(x)` in a compile-time expression: evaluate
        // the argument and tag the result's signedness so an enclosing cast or
        // extension sign- vs zero-extends correctly (RISC-V decoder immediate
        // functions: `imm_t'($signed({op.imm_11_0}))`).
        const sys_func_call* sfc = any_cast<const sys_func_call*>(operand);
        std::string fn = sfc ? std::string(sfc->VpiName()) : "";
        if ((fn == "$signed" || fn == "$unsigned") && sfc->Tf_call_args() &&
            !sfc->Tf_call_args()->empty()) {
            val = evaluate_single_operand((*sfc->Tf_call_args())[0], local_vars);
            if (fn == "$signed") val.flags |= RTLIL::CONST_FLAG_SIGNED;
            else                 val.flags &= ~RTLIL::CONST_FLAG_SIGNED;
        } else if (fn == "$clog2" && sfc->Tf_call_args() && !sfc->Tf_call_args()->empty()) {
            // `$clog2` inside a compile-time evaluated function body:
            // common_cells cc_pkg::idx_width's `return unsigned'($clog2(num_idx))`
            // evaluated to EMPTY here, so `HtIdxWidth = idx_width(HtCapacity)`
            // (only reached by our evaluator when Surelog could not fold the
            // argument) came out 0 and cc_id_queue's head/tail index fields
            // vanished.
            RTLIL::Const a = evaluate_single_operand((*sfc->Tf_call_args())[0], local_vars);
            if (a.size() > 0) {
                uint64_t n = (uint64_t)a.as_int();
                int r = 0;
                if (n > 1) { uint64_t v = n - 1; while (v) { v >>= 1; r++; } }
                val = RTLIL::Const(r, 32);
            }
        }
    }
    return val;
}

RTLIL::Const UhdmImporter::evaluate_operation_const(const operation* op,
                                                    const std::map<std::string, RTLIL::Const>& local_vars) {
    if (!op) return RTLIL::Const();

    int op_type = op->VpiOpType();
    auto operands = op->Operands();

    if (!operands || operands->empty()) {
        return RTLIL::Const();
    }

    // A comparison with a std_ulogic metavalue (see vhdl_std_ulogic_compare).
    if (RTLIL::SigSpec folded; vhdl_std_ulogic_compare(op, folded)) return folded.as_const();

    // `(others => '0')` / `(others => (others => '0'))`: an aggregate whose
    // ONLY choice is `others` with an all-zero value.  The evaluator does
    // not model aggregates, but this one is the zero-extended empty value
    // it always read as, and it is the common VHDL reset (`mc.memory :=
    // (others => (others => '0'))`, nvc issue852): it must not make the
    // whole fold X.  Any other aggregate stays unsupported.
    if (op_type == vpiAssignmentPatternOp && operands->size() == 1 &&
        (*operands)[0] && (*operands)[0]->UhdmType() == UHDM::uhdmtagged_pattern) {
        auto tp = any_cast<const UHDM::tagged_pattern*>((*operands)[0]);
        std::string tn(tp->VpiName());
        if (tn.empty() && tp->Typespec()) {
            tn = std::string(tp->Typespec()->VpiName());
            if (tn.empty() && tp->Typespec()->Actual_typespec()) tn = std::string(tp->Typespec()->Actual_typespec()->VpiName());
        }
        if ((tn == "others" || tn == "default") && tp->Pattern()) {
            const bool saved_unsupported = feval_unsupported_;
            feval_unsupported_ = false;
            RTLIL::Const v = evaluate_single_operand(tp->Pattern(), local_vars);
            const bool inner_unsupported = feval_unsupported_;
            feval_unsupported_ = saved_unsupported;
            bool zero = !inner_unsupported;
            for (int i = 0; zero && i < v.size(); i++) zero = v[i] == RTLIL::State::S0;
            if (zero) return RTLIL::Const();
        }
    }

    // A VHDL operator other than `=` / `/=` with a RECORD operand is a
    // user-defined overload that the UHDM model does not bind to its
    // function (Surelog #4704) -- math_complex's `*` on COMPLEX.  The
    // inliner refuses it; folded here it read as 0, and once a `return`
    // ended a call (#2278) nothing else made the fold fail: GhdlGna
    // issue2572's weight(DIM) became a constant 0 instead of exp(j*2*pi*k/n).
    if (is_vhdl_source(op) && op_type != vpiEqOp && op_type != vpiNeqOp)
        for (auto o : *operands)
            if (vhdl_record_operand(o))
                log_error("%s:%d: an operator on a record operand is a user-defined overload, which "
                          "the UHDM model does not bind to its function (Surelog #4704); not supported\n",
                          [&] { std::string f(op->VpiFile()); auto sl = f.rfind('/');
                                return sl == std::string::npos ? f : f.substr(sl + 1); }().c_str(),
                          (int)op->VpiLineNo());

    // #2420: a QUALIFIED record aggregate (`t_rec'(elem => arg)`): the
    // record type lays it out.
    if (op_type == vpiCastOp && is_vhdl_source(op) && operands->size() == 1 && op->Typespec())
        if (auto agg = dynamic_cast<const operation*>((*operands)[0]);
            agg && agg->VpiOpType() == vpiAssignmentPatternOp)
            if (auto st = dynamic_cast<const struct_typespec*>(op->Typespec()->Actual_typespec())) {
                RTLIL::Const v = evaluate_pattern_const(agg, st, local_vars);
                if (v.size() > 0) return v;
            }

    // A QUALIFIED aggregate (`integer_vector'(0 => -init)`): each element at
    // the element width, in the folded layout (the left element at the
    // high end).  As a plain cast of an aggregate it folded to 0 (#2279).
    if (op_type == vpiCastOp && is_vhdl_source(op) && operands->size() == 1 && op->Typespec())
        if (auto agg = dynamic_cast<const operation*>((*operands)[0]);
            agg && agg->VpiOpType() == vpiAssignmentPatternOp && agg->Operands() && !agg->Operands()->empty())
            if (auto at = dynamic_cast<const array_typespec*>(op->Typespec()->Actual_typespec());
                at && at->Elem_typespec() && at->Elem_typespec()->Actual_typespec()) {
                const typespec* ets = at->Elem_typespec()->Actual_typespec();
                int ew = get_width_from_typespec(ets, current_instance);
                bool esg = is_typespec_signed(ets) || is_vhdl_integer_ts(ets);
                std::vector<std::pair<long long, const any*>> items;
                bool ok = ew > 0;
                for (auto o : *agg->Operands()) {
                    if (auto tp = dynamic_cast<const tagged_pattern*>(o)) {
                        std::string nm(tp->VpiName());
                        char* endp = nullptr;
                        long long k = nm.empty() ? 0 : std::strtoll(nm.c_str(), &endp, 10);
                        if (nm.empty() || !endp || *endp || !tp->Pattern()) { ok = false; break; }
                        items.push_back({k, tp->Pattern()});
                    } else {
                        items.push_back({(long long)items.size(), o});
                    }
                }
                if (ok) {
                    std::stable_sort(items.begin(), items.end(),
                                     [](const auto& x, const auto& y) { return x.first < y.first; });
                    RTLIL::SigSpec out;   // appended LSB first: the last element first
                    for (auto it = items.rbegin(); it != items.rend(); ++it) {
                        RTLIL::Const v = it->second->VpiType() == vpiOperation
                                             ? evaluate_operation_const(any_cast<const operation*>(it->second), local_vars)
                                             : evaluate_single_operand(it->second, local_vars);
                        if (v.size() == 0) { ok = false; break; }
                        RTLIL::SigSpec e(v);
                        if (e.size() < ew) e.extend_u0(ew, esg || (v.flags & RTLIL::CONST_FLAG_SIGNED));
                        else e = e.extract(0, ew);
                        out.append(e);
                    }
                    if (ok) return out.as_const();
                }
            }

    // Handle ternary (vpiConditionOp) with LAZY evaluation
    // Must evaluate condition first, then only the taken branch
    if (op_type == vpiConditionOp && operands->size() >= 3) {
        RTLIL::Const cond = evaluate_single_operand((*operands)[0], local_vars);
        if (!cond.is_fully_zero()) {
            return evaluate_single_operand((*operands)[1], local_vars);
        } else {
            return evaluate_single_operand((*operands)[2], local_vars);
        }
    }

    // Evaluate operands eagerly for all other operations
    std::vector<RTLIL::Const> operand_values;
    for (auto operand : *operands) {
        operand_values.push_back(evaluate_single_operand(operand, local_vars));
    }
    
    // Arithmetic runs at the widest operand's width, 64 bits at most.  It
    // used to run at 32 bits (`as_int`), so a `longint unsigned` LCG —
    //     longint unsigned A = 2147483629, C = 2147483587, M = 2**31 - 1;
    //     rand = (A * seed + C) % M;
    // (common_cells cc_sub_per_hash's permutation generator) wrapped the
    // product at 32 bits, and `%` then divided a NEGATIVE int: every
    // table entry was wrong.  A 64-bit local's value is taken unsigned
    // (the SV expression is unsigned as soon as one operand is).
    auto arith_width = [&]() -> int {
        int w = 32;
        for (auto& v : operand_values) w = std::max(w, v.size());
        return std::min(w, 64);
    };
    auto as_u64 = [](const RTLIL::Const& c) -> uint64_t {
        uint64_t v = 0;
        for (int i = std::min(64, c.size()) - 1; i >= 0; i--)
            v = (v << 1) | (c[i] == RTLIL::State::S1 ? 1 : 0);
        return v;
    };
    auto wide_const = [](uint64_t v, int w) -> RTLIL::Const {
        RTLIL::Const c(0, w);
        for (int i = 0; i < w; i++) c.set(i, ((v >> i) & 1) ? RTLIL::State::S1 : RTLIL::State::S0);
        return c;
    };
    // Bitwise and relational operators run at the WIDER operand's width.
    // They used to go through `as_int()`, i.e. 32 bits: verilog-ethernet's
    // lfsr_mask walks `for (data_mask = {1'b1, {63{1'b0}}}; data_mask != 0;
    // data_mask >>= 1)` -- the guard read the low 32 bits of a value whose
    // only set bit is 63, saw 0 and never entered the loop, and every
    // 58-bit `lfsr_mask_state[j-1] ^ state_val` lost its upper 26 bits.
    // Narrow (<= 32-bit) operands keep the historical signed `int`
    // comparison so `integer` loop guards (`i >= 0`) still terminate.
    auto max_width = [&]() -> int {
        int w = 1;
        for (auto& v : operand_values) w = std::max(w, v.size());
        return w;
    };
    auto narrow = [&]() -> bool {
        for (auto& v : operand_values) if (v.size() > 32) return false;
        return true;
    };
    const bool opnds_signed = operands_all_signed(op);
    auto wide_bitwise = [&](RTLIL::Const (*f)(const RTLIL::Const&, const RTLIL::Const&, bool, bool, int)) {
        return f(operand_values[0], operand_values[1], opnds_signed, opnds_signed, max_width());
    };
    auto wide_compare = [&](RTLIL::Const (*f)(const RTLIL::Const&, const RTLIL::Const&, bool, bool, int)) {
        return f(operand_values[0], operand_values[1], opnds_signed, opnds_signed, 1);
    };

    // #2420: VHDL arithmetic and ordering have no undefined operand: an
    // integer is never 'X', and `<` on a vector holding 'U' is no number.
    // The evaluator reads X as 0 below, so an undefined operand (an input
    // the reader could not give a value, like ecp5pll's `request` record of
    // generics) went on to a defined, wrong result; and a VHDL division by
    // zero is an error, not 0.  The fold gives up instead.
    if (is_vhdl_source(op)) {
        bool arith = false;
        switch (op_type) {
            case vpiAddOp: case vpiSubOp: case vpiMultOp: case vpiDivOp: case vpiModOp:
            case vpiPowerOp: case vpiMinusOp: case vpiAbsOp:
            case vpiLtOp: case vpiLeOp: case vpiGtOp: case vpiGeOp:
                arith = true;
                break;
            default:
                break;
        }
        if (arith) {
            for (auto& v : operand_values)
                if (v.size() == 0 || !v.is_fully_def()) {
                    if (!feval_unsupported_)
                        log_warning("compile-time evaluation: VHDL arithmetic or ordering at line %d has an "
                                    "undefined operand (#2420, #2426)\n", op->VpiLineNo());
                    feval_unsupported_ = true;
                    return RTLIL::Const();
                }
            if ((op_type == vpiDivOp || op_type == vpiModOp) && operand_values.size() >= 2 &&
                operand_values[1].is_fully_zero()) {
                if (!feval_unsupported_)
                    log_warning("compile-time evaluation: VHDL division by zero at line %d\n", op->VpiLineNo());
                feval_unsupported_ = true;
                return RTLIL::Const();
            }
        }
    }

    // Perform the operation
    switch (op_type) {
        case vpiAddOp:
            if (operand_values.size() >= 2) {
                int w = arith_width();
                if (w > 32)
                    return wide_const(as_u64(operand_values[0]) + as_u64(operand_values[1]), w);
                int result = operand_values[0].as_int() + operand_values[1].as_int();
                return RTLIL::Const(result, 32);
            }
            break;
            
        case vpiSubOp:
            if (operand_values.size() >= 2) {
                int w = arith_width();
                if (w > 32)
                    return wide_const(as_u64(operand_values[0]) - as_u64(operand_values[1]), w);
                int result = operand_values[0].as_int() - operand_values[1].as_int();
                return RTLIL::Const(result, 32);
            }
            break;
            
        case vpiMultOp:
            if (operand_values.size() >= 2) {
                int w = arith_width();
                if (w > 32)
                    return wide_const(as_u64(operand_values[0]) * as_u64(operand_values[1]), w);
                int result = operand_values[0].as_int() * operand_values[1].as_int();
                return RTLIL::Const(result, 32);
            }
            break;
            
        case vpiBitXorOp:  // XOR operator (^)
            if (operand_values.size() >= 2) {
                RTLIL::Const result = wide_bitwise(RTLIL::const_xor);
                if (mode_debug)
                    uhdm_trace("      XOR: %s ^ %s = %s\n", operand_values[0].as_string().c_str(),
                        operand_values[1].as_string().c_str(), result.as_string().c_str());
                return result;
            }
            break;
            
        case vpiEqOp:  // ==
            if (operand_values.size() >= 2) {
                if (!narrow()) return wide_compare(RTLIL::const_eq);
                bool result = operand_values[0].as_int() == operand_values[1].as_int();
                return RTLIL::Const(result ? 1 : 0, 1);
            }
            break;
            
        case vpiLeOp:  // <=
            if (operand_values.size() >= 2) {
                if (!narrow()) return wide_compare(RTLIL::const_le);
                bool result = operand_values[0].as_int() <= operand_values[1].as_int();
                return RTLIL::Const(result ? 1 : 0, 1);
            }
            break;
            
        case vpiLtOp:  // <
            if (operand_values.size() >= 2) {
                if (!narrow()) return wide_compare(RTLIL::const_lt);
                bool result = operand_values[0].as_int() < operand_values[1].as_int();
                return RTLIL::Const(result ? 1 : 0, 1);
            }
            break;
            
        case vpiGeOp:  // >=
            if (operand_values.size() >= 2) {
                if (!narrow()) return wide_compare(RTLIL::const_ge);
                bool result = operand_values[0].as_int() >= operand_values[1].as_int();
                return RTLIL::Const(result ? 1 : 0, 1);
            }
            break;
            
        case vpiGtOp:  // >
            if (operand_values.size() >= 2) {
                if (!narrow()) return wide_compare(RTLIL::const_gt);
                bool result = operand_values[0].as_int() > operand_values[1].as_int();
                return RTLIL::Const(result ? 1 : 0, 1);
            }
            break;
            
        case vpiNeqOp:  // !=
            if (operand_values.size() >= 2) {
                if (mode_debug) log("      NEQ: %s != %s (narrow=%d)\n", operand_values[0].as_string().c_str(), operand_values[1].as_string().c_str(), narrow() ? 1 : 0);
                if (!narrow()) return wide_compare(RTLIL::const_ne);
                bool result = operand_values[0].as_int() != operand_values[1].as_int();
                return RTLIL::Const(result ? 1 : 0, 1);
            }
            break;
            
        case vpiBitNegOp:  // Bitwise negation (~)
            if (operand_values.size() >= 1) {
                int res_len = std::max(operand_values[0].size(), 1);
                RTLIL::Const result_c = RTLIL::const_not(operand_values[0], RTLIL::Const(), false, false, res_len);
                return result_c;
            }
            break;

        case vpiNotOp:  // VHDL `not` (bitwise on a vector, logical on a bit/boolean); SV `!`
            // #2420: GhdlGna issue301's calc_transitions (`not v(i)` on a
            // std_logic) and nvc's init_ieee_no_warning came out X.
            if (operand_values.size() >= 1 && operand_values[0].size() > 0 &&
                operand_values[0].is_fully_def()) {
                if (is_vhdl_source(op))
                    return RTLIL::const_not(operand_values[0], RTLIL::Const(), false, false,
                                            operand_values[0].size());
                return RTLIL::Const(operand_values[0].as_bool() ? 0 : 1, 1);
            }
            break;

        case vpiAbsOp:  // VHDL `abs`: the operand is a signed INTEGER (or a signed vector)
            // #2420: GhdlSynth issue1926's f_ecp5pll came out X.
            if (operand_values.size() >= 1 && operand_values[0].size() > 0 &&
                operand_values[0].is_fully_def()) {
                const RTLIL::Const& v = operand_values[0];
                if (v[v.size() - 1] != RTLIL::State::S1) return v;
                return RTLIL::const_neg(v, RTLIL::Const(), true, false, v.size());
            }
            break;

        case vpiMinusOp:  // Unary minus (-)
            if (operand_values.size() >= 1) {
                if (operand_values[0].size() > 32)
                    return RTLIL::const_neg(operand_values[0], RTLIL::Const(), true, false, operand_values[0].size());
                int result = -operand_values[0].as_int();
                return RTLIL::Const(result, operand_values[0].size());
            }
            break;

        case vpiRShiftOp:  // Right shift (>>)
            if (operand_values.size() >= 2) {
                int res_len = std::max(operand_values[0].size(), 1);
                RTLIL::Const result_c = RTLIL::const_shr(operand_values[0], operand_values[1], false, false, res_len);
                return result_c;
            }
            break;

        case vpiLShiftOp:  // Left shift (<<)
            if (operand_values.size() >= 2) {
                int res_len = std::max(operand_values[0].size(), 1);
                RTLIL::Const result_c = RTLIL::const_shl(operand_values[0], operand_values[1], false, false, res_len);
                return result_c;
            }
            break;

        case vpiConcatOp: {  // Concatenation ({a, b, ...})
            // A VHDL ARRAY local used WHOLE (`return init & two;`): the
            // evaluator keeps it lowest index first, the concatenation
            // wants its LEFT element first (at the high end) -- the same
            // thing only for a descending range (#2286 (a)).
            if (is_vhdl_source(op))
                for (size_t i = 0; i < operands->size() && i < operand_values.size(); i++)
                    if (auto r = dynamic_cast<const ref_obj*>((*operands)[i]); r && r->VpiType() == vpiRefObj) {
                        std::string nm(r->VpiName());
                        auto rg = vhdl_local_ranges_.find(nm);
                        auto ewi = array_local_element_widths.find(nm);
                        if (!local_vars.count(nm) || rg == vhdl_local_ranges_.end() ||
                            ewi == array_local_element_widths.end() || !array_local_unpacked_names.count(nm))
                            continue;
                        int64_t l = rg->second.first, rr = rg->second.second;
                        int ew = ewi->second, n = (int)(std::llabs(l - rr) + 1);
                        RTLIL::Const& ov = operand_values[i];
                        if (l >= rr || n < 2 || ew <= 0 || ov.size() != n * ew) continue;
                        RTLIL::Const rev = ov;
                        for (int k = 0; k < n; k++)
                            for (int b = 0; b < ew; b++)
                                rev.set(k * ew + b, ov[(n - 1 - k) * ew + b]);
                        ov = rev;
                    }
            // `return int_vector'(a, b) & c;` of a function returning an
            // ARRAY: a SCALAR operand is one element, at the element's width.
            // At its own (a 64-bit integer formal) the result came out one
            // element too wide, and v(2) of the 3-element target read 0
            // (#2414).
            if (is_vhdl_source(op) && op->VpiParent() && op->VpiParent()->UhdmType() == uhdmreturn_stmt) {
                const UHDM::function* rf = nullptr;
                for (const UHDM::any* p = op->VpiParent(); p && !rf; p = p->VpiParent())
                    rf = dynamic_cast<const UHDM::function*>(p);
                auto rat = (rf && rf->Return() && rf->Return()->Typespec())
                               ? dynamic_cast<const UHDM::array_typespec*>(rf->Return()->Typespec()->Actual_typespec())
                               : nullptr;
                const UHDM::typespec* ets = (rat && rat->Elem_typespec()) ? rat->Elem_typespec()->Actual_typespec() : nullptr;
                int rew = (ets && !dynamic_cast<const UHDM::array_typespec*>(ets))
                              ? get_width_from_typespec(ets, current_instance) : 0;
                auto scalar_of = [&](const UHDM::any* o) -> bool {
                    const UHDM::ref_typespec* rt = nullptr;
                    if (auto r = dynamic_cast<const ref_obj*>(o); r && r->VpiType() == vpiRefObj) {
                        if (auto io = dynamic_cast<const io_decl*>(r->Actual_group())) rt = io->Typespec();
                        else if (auto ex = dynamic_cast<const expr*>(r->Actual_group())) rt = ex->Typespec();
                    } else if (auto c = dynamic_cast<const constant*>(o)) {
                        return c->VpiConstType() == vpiDecConst || c->VpiConstType() == vpiIntConst ||
                               c->VpiConstType() == vpiUIntConst;
                    }
                    const UHDM::typespec* t = rt ? rt->Actual_typespec() : nullptr;
                    return t && (t->UhdmType() == uhdminteger_typespec || t->UhdmType() == uhdmint_typespec);
                };
                if (rew > 1)
                    for (size_t i = 0; i < operands->size() && i < operand_values.size(); i++)
                        if (scalar_of((*operands)[i]) && operand_values[i].size() != rew) {
                            RTLIL::SigSpec e(operand_values[i]);
                            if (e.size() < rew) e.extend_u0(rew, true);
                            else e = e.extract(0, rew);
                            operand_values[i] = e.as_const();
                        }
            }
            RTLIL::Const::Builder builder;
            // Concatenation: MSB first, so iterate in reverse to build LSB-first RTLIL::Const
            for (int i = (int)operand_values.size() - 1; i >= 0; i--) {
                for (int j = 0; j < operand_values[i].size(); j++) {
                    builder.push_back(operand_values[i][j]);
                }
            }
            return builder.build();
        }

        case vpiBitAndOp:  // Bitwise AND (&)
            if (operand_values.size() >= 2)
                return wide_bitwise(RTLIL::const_and);
            break;

        case vpiBitOrOp:  // Bitwise OR (|)
            if (operand_values.size() >= 2)
                return wide_bitwise(RTLIL::const_or);
            break;

        case vpiBitXNorOp:  // Bitwise XNOR (~^)
            if (operand_values.size() >= 2)
                return wide_bitwise(RTLIL::const_xnor);
            break;

        case vpiLogAndOp:  // Logical AND (&&)
            if (operand_values.size() >= 2) {
                bool result = !operand_values[0].is_fully_zero() && !operand_values[1].is_fully_zero();
                return RTLIL::Const(result ? 1 : 0, 1);
            }
            break;

        case vpiLogOrOp:  // Logical OR (||)
            if (operand_values.size() >= 2) {
                bool result = !operand_values[0].is_fully_zero() || !operand_values[1].is_fully_zero();
                return RTLIL::Const(result ? 1 : 0, 1);
            }
            break;

        case vpiDivOp:  // Division (/)
            if (operand_values.size() >= 2) {
                int w = arith_width();
                if (w > 32) {
                    uint64_t d = as_u64(operand_values[1]);
                    if (d != 0) return wide_const(as_u64(operand_values[0]) / d, w);
                    log_warning("Division by zero in compile-time evaluation\n");
                    return RTLIL::Const(0, w);
                }
                int divisor = operand_values[1].as_int();
                if (divisor != 0) {
                    int result = operand_values[0].as_int() / divisor;
                    return RTLIL::Const(result, 32);
                }
                log_warning("Division by zero in compile-time evaluation\n");
                return RTLIL::Const(0, 32);
            }
            break;

        case vpiModOp:  // Modulus (%)
            if (operand_values.size() >= 2) {
                int w = arith_width();
                if (w > 32) {
                    uint64_t d = as_u64(operand_values[1]);
                    if (d != 0) return wide_const(as_u64(operand_values[0]) % d, w);
                    log_warning("Modulus by zero in compile-time evaluation\n");
                    return RTLIL::Const(0, w);
                }
                int divisor = operand_values[1].as_int();
                if (divisor != 0) {
                    int result = operand_values[0].as_int() % divisor;
                    return RTLIL::Const(result, 32);
                }
                log_warning("Modulus by zero in compile-time evaluation\n");
                return RTLIL::Const(0, 32);
            }
            break;

        case vpiVhdlModOp:  // VHDL `mod`: the result has the sign of the divisor
            // numeric_std's to_unsigned computes every bit as `I_VAL mod 2`;
            // unsupported here, a function that calls it (a RAM initialiser,
            // #2124) folded to 0.  VHDL INTEGER is signed.
            if (operand_values.size() >= 2) {
                int w = std::max(arith_width(), 1);
                if (!operand_values[1].as_bool()) {
                    log_warning("Modulus by zero in compile-time evaluation\n");
                    return RTLIL::Const(0, w);
                }
                return RTLIL::const_modfloor(operand_values[0], operand_values[1], true, true, w);
            }
            break;

        case vpiPowerOp:  // Power (**) — fpnew_pkg::bias() = 2**(EXP_BITS-1)-1
            if (operand_values.size() >= 2) {
                int64_t base = operand_values[0].as_int();
                int64_t exp = operand_values[1].as_int();
                int64_t result;
                if (exp < 0) {
                    // Integer semantics (LRM 11.4.3): only |base|==1 survives
                    result = (base == 1)    ? 1
                             : (base == -1) ? ((exp & 1) ? -1 : 1)
                                            : 0;
                } else {
                    result = 1;
                    for (int64_t i = 0; i < exp && i < 63; i++) result *= base;
                }
                // A result that does not fit 32 bits is a 64-bit context
                // value: `longint unsigned M = 2**32;` (common_cells
                // cc_sub_per_hash's xor-stage LCG) folded to 0 and the
                // following `% M` was a "Modulus by zero" — every xor table
                // entry came out 0.  Narrower results keep the 32-bit form.
                if (result < INT32_MIN || result > (int64_t)UINT32_MAX)
                    return wide_const((uint64_t)result, 64);
                return RTLIL::Const((int)result, 32);
            }
            break;

        case vpiCastOp: {  // T'(expr) — resize the folded operand to the cast width
            if (operand_values.empty()) break;
            RTLIL::Const cv = operand_values[0];
            int target_width = 0;
            const typespec* ts = nullptr;
            if (auto rt = op->Typespec()) ts = rt->Actual_typespec();
            // A VHDL conversion to an unconstrained vector type
            // (`unsigned(b)`) keeps the operand's width, as on the import
            // path; measured by its rangeless type it truncated to 1 bit.
            if (ts && is_vhdl_source(op) && is_unconstrained_vector_ts(ts)) return cv;
            // ...and so does a qualified aggregate of an unconstrained ARRAY
            // type (`MemBlockType'(0 to 15 => BaseU)`, a replication by the
            // time it gets here): measured by its type it kept ONE element
            // (nvc array16 initialised 1 of 16 rows).
            if (ts && is_vhdl_source(op))
                if (auto uat = dynamic_cast<const array_typespec*>(ts); uat && (!uat->Ranges() || uat->Ranges()->empty()))
                    return cv;
            if (ts) {
                // Literal / parameterized size cast `N'(...)` / `WIDTH'(...)`:
                // Surelog stores the width as the integer_typespec's VpiValue.
                if (ts->VpiType() == vpiIntegerTypespec) {
                    auto its = any_cast<const integer_typespec*>(ts);
                    RTLIL::Const wc = extract_const_from_value(std::string(its->VpiValue()));
                    if (wc.size() > 0) target_width = wc.as_int();
                } else if (ts->VpiType() == vpiIntTypespec) {
                    auto its = any_cast<const int_typespec*>(ts);
                    if (its && !its->VpiName().empty()) {
                        RTLIL::Const wc = extract_const_from_value(std::string(its->VpiValue()));
                        if (wc.size() > 0) target_width = wc.as_int();
                    }
                }
                if (target_width <= 0)
                    target_width = get_width_from_typespec(const_cast<typespec*>(ts), nullptr);
            }
            if (target_width <= 0) return cv;   // unknown width: pass value through
            // Extension sign comes from the OPERAND expression ($signed/$unsigned
            // /signed typedef), matching the elaborated-path cast handler.
            bool src_signed = (cv.flags & RTLIL::CONST_FLAG_SIGNED) != 0;
            if (op->Operands() && !op->Operands()->empty())
                if (auto se = any_cast<const expr*>(op->Operands()->at(0)))
                    src_signed = is_expr_signed(se) || src_signed;
            RTLIL::State fill = (src_signed && cv.size() > 0)
                                    ? cv.back() : RTLIL::State::S0;
            cv.resize(target_width, fill);
            if (ts && is_typespec_signed(ts)) cv.flags |= RTLIL::CONST_FLAG_SIGNED;
            return cv;
        }

        // Reduction operators (`^x`, `&x`, `|x`, their negations; VHDL-2008
        // unary and / or / xor).  They were not modelled: since the
        // evaluator gives up on what it cannot compute, a function using one
        // (OpenTitan's prim_secded_*_enc, `data_o[32] = ^(data_o & MASK)`)
        // came out all X, and earlgrey's rv_core_ibex / tlul_socket_1n read
        // the integrity bits of a constant as the constant `x`.
        case vpiUnaryAndOp:
        case vpiUnaryNandOp:
        case vpiUnaryOrOp:
        case vpiUnaryNorOp:
        case vpiUnaryXorOp:
        case vpiUnaryXNorOp:
            if (operand_values.size() >= 1 && operand_values[0].size() > 0) {
                const RTLIL::Const& v = operand_values[0];
                switch (op_type) {
                    case vpiUnaryAndOp: return RTLIL::const_reduce_and(v, RTLIL::Const(), false, false, 1);
                    case vpiUnaryNandOp:
                        return RTLIL::const_not(RTLIL::const_reduce_and(v, RTLIL::Const(), false, false, 1),
                                                RTLIL::Const(), false, false, 1);
                    case vpiUnaryOrOp: return RTLIL::const_reduce_or(v, RTLIL::Const(), false, false, 1);
                    case vpiUnaryNorOp:
                        return RTLIL::const_not(RTLIL::const_reduce_or(v, RTLIL::Const(), false, false, 1),
                                                RTLIL::Const(), false, false, 1);
                    case vpiUnaryXorOp: return RTLIL::const_reduce_xor(v, RTLIL::Const(), false, false, 1);
                    default: return RTLIL::const_reduce_xnor(v, RTLIL::Const(), false, false, 1);
                }
            }
            break;

        case vpiMultiConcatOp: {  // Replication ({N{value}})
            // Was unsupported: `{1'b1, {DATA_WIDTH-1{1'b0}}}` folded to `1`
            // (the replication came back EMPTY and the concat swallowed it),
            // so verilog-ethernet lfsr's `for (data_mask = {1'b1, ...};
            // data_mask != 0; data_mask >>= 1)` ran ONCE with the wrong
            // mask and every CRC matrix entry was wrong (axis_gmii_tx /
            // eth_mac_1g co-sim divergences, formally invisible at seq 4).
            if (operand_values.size() >= 2) {
                int n = operand_values[0].as_int();
                if (n < 0) n = 0;
                if (n > 65536) n = 65536;
                RTLIL::Const::Builder builder;
                for (int k = 0; k < n; k++)
                    for (int j = 0; j < operand_values[1].size(); j++)
                        builder.push_back(operand_values[1][j]);
                return builder.build();
            }
            break;
        }

        default:
            log_warning("Unsupported operation type %d in compile-time evaluation\n", op_type);
            feval_unsupported_ = true;
            break;
    }

    return RTLIL::Const();
}

// Helper to handle recursive function calls
RTLIL::Const UhdmImporter::evaluate_recursive_function_call(const func_call* fc,
                                                           const std::map<std::string, RTLIL::Const>& parent_vars) {
    if (!fc) return RTLIL::Const();
    refuse_vhdl_real_call(fc);
    
    const function* func_def = fc->Function();
    if (!func_def) {
        log_warning("Function definition not found for recursive call\n");
        return RTLIL::Const();
    }
    
    // Collect argument values
    std::vector<RTLIL::Const> arg_values;
    if (fc->Tf_call_args()) {
        for (auto arg : *fc->Tf_call_args()) {
            RTLIL::Const val;
            if (arg->VpiType() == vpiConstant) {
                const constant* c = any_cast<const constant*>(arg);
                RTLIL::SigSpec sig = import_constant(c);
                if (sig.is_fully_const()) {
                    val = sig.as_const();
                }
            } else if (arg->VpiType() == vpiRefObj) {
                const ref_obj* ref = any_cast<const ref_obj*>(arg);
                std::string var_name = std::string(ref->VpiName());
                if (parent_vars.count(var_name)) {
                    val = parent_vars.at(var_name);
                } else {
                    // Enum const / package parameter — the shared resolver
                    // knows these.
                    val = evaluate_single_operand(ref, parent_vars);
                }
            } else if (arg->VpiType() == vpiOperation) {
                const operation* op = any_cast<const operation*>(arg);
                // An AGGREGATE actual (`J * (n, 0)` once Surelog binds a
                // user operator on a record, #4704) has no type of its own:
                // its formal's type lays it out, as a returned aggregate is
                // laid out by the return type.
                if (op->VpiOpType() == vpiAssignmentPatternOp && is_vhdl_source(op) && func_def->Io_decls() &&
                    arg_values.size() < func_def->Io_decls()->size()) {
                    const io_decl* fio = (*func_def->Io_decls())[arg_values.size()];
                    if (fio && fio->Typespec() && fio->Typespec()->Actual_typespec())
                        val = evaluate_pattern_const(op, fio->Typespec()->Actual_typespec(), parent_vars);
                }
                if (val.size() == 0)
                    val = evaluate_operation_const(op, parent_vars);
            } else if (arg->VpiType() == vpiFuncCall) {
                const func_call* nested_fc = any_cast<const func_call*>(arg);
                val = evaluate_recursive_function_call(nested_fc, parent_vars);
            } else {
                // hier_path (`res.exp_bits` as a nested-call argument —
                // fpnew_pkg::super_format's `maximum(res.exp_bits, ...)`),
                // bit/part-selects, casts: previously DROPPED to an empty
                // value, so the accumulate-max collapsed to the last
                // iteration's operand.
                val = evaluate_single_operand(arg, parent_vars);
            }
            arg_values.push_back(val);
        }
    }
    
    // Recursively evaluate the function.  Its actuals go with it: a VHDL
    // unconstrained array formal takes its range from the actual, which for a
    // nested call is usually a LOCAL of the calling body (#2424).
    std::map<std::string, RTLIL::Const> output_params;
    feval_nested_call_ = true;   // reset by the callee on entry
    feval_call_ = is_vhdl_source(func_def) ? fc : nullptr;
    return evaluate_function_call(func_def, arg_values, output_params);
}


RTLIL::SigSpec UhdmImporter::extract_function_return_value(const any* stmt, const std::string& func_name, int width) {
    if (!stmt) {
        return RTLIL::SigSpec(RTLIL::State::Sx, width);
    }
    
    // Handle different statement types
    switch (stmt->UhdmType()) {
        case uhdmassignment: {
            const assignment* assign = any_cast<const assignment*>(stmt);
            if (assign && assign->Lhs()) {
                const ref_obj* lhs = any_cast<const ref_obj*>(assign->Lhs());
                if (lhs && std::string(lhs->VpiName()) == func_name) {
                    // This is an assignment to the function name - the return value
                    if (assign->Rhs()) {
                        return import_expression(any_cast<const expr*>(assign->Rhs()));
                    }
                }
            }
            break;
        }
        case uhdmbegin:
        case uhdmnamed_begin: {
            // Look for assignments in begin/end blocks
            const begin* bg = any_cast<const begin*>(stmt);
            if (bg && bg->Stmts()) {
                for (auto s : *bg->Stmts()) {
                    RTLIL::SigSpec ret = extract_function_return_value(s, func_name, width);
                    if (!ret.is_fully_undef()) {
                        return ret;
                    }
                }
            }
            break;
        }
        case uhdmif_else: {
            // For if/else, we'd need to handle both branches
            // For now, just try to extract from the if branch
            const if_else* ie = any_cast<const if_else*>(stmt);
            if (ie && ie->VpiStmt()) {
                return extract_function_return_value(ie->VpiStmt(), func_name, width);
            }
            break;
        }
        default:
            // For other statement types, return undefined
            break;
    }
    
    return RTLIL::SigSpec(RTLIL::State::Sx, width);
}

// The protected body (a class_defn with variables) of a VHDL variable of a
// protected type, or null.
const UHDM::class_defn* vhdl_protected_class_of(const UHDM::any* v) {
    auto cv = dynamic_cast<const UHDM::class_var*>(v);
    if (!cv || !cv->Typespec()) return nullptr;
    auto ct = dynamic_cast<const UHDM::class_typespec*>(cv->Typespec()->Actual_typespec());
    if (!ct || !ct->Class_defn()) return nullptr;
    auto cd = ct->Class_defn();
    if (!cd->Variables() || cd->Variables()->empty()) return nullptr;
    return cd;
}

// Is `mc` a call of a method of a VHDL protected-type variable, with a body?
// `obj` gets the variable's name (the prefix of its state wires).
bool vhdl_protected_method_object(const UHDM::method_func_call* mc, std::string& obj) {
    if (!mc || !mc->Function() || !mc->Function()->Stmt() || !is_vhdl_source(mc)) return false;
    return vhdl_protected_prefix_class(mc->Prefix(), obj) != nullptr;
}

void vhdl_protected_state_keys(const UHDM::class_defn* cd, const std::string& prefix,
                               std::vector<std::pair<std::string, const UHDM::variables*>>& out, int depth) {
    if (!cd || !cd->Variables() || depth > 8) return;
    for (auto mv : *cd->Variables()) {
        // A file or an access object is simulation-only: no state to keep.
        if (mv->UhdmType() == UHDM::uhdmchandle_var) continue;
        std::string k = prefix + std::string(mv->VpiName());
        if (auto inner = vhdl_protected_class_of(mv))
            vhdl_protected_state_keys(inner, k + ".", out, depth + 1);
        else
            out.push_back({k, mv});
    }
}

// The protected body of the object a method call's PREFIX names, or null.
// The prefix may be a PATH to a protected member of a protected object
// (`pv.c1`, a hier_path of ref_objs bound to class_vars): Surelog gives that
// shape to a call through an ALIAS of a private variable's method (`alias
// inc1 is c1.increment [];` called as `pv.inc1`, #2348).  The object is then
// `pv.c1`, whose state is `pv.c1.<member>`.
const UHDM::class_defn* vhdl_protected_prefix_class(const UHDM::any* prefix, std::string& obj) {
    if (auto hp = dynamic_cast<const UHDM::hier_path*>(prefix)) {
        if (!is_vhdl_source(hp) || !hp->Path_elems() || hp->Path_elems()->size() < 2) return nullptr;
        const UHDM::class_defn* cd = nullptr;
        std::string path;
        for (auto el : *hp->Path_elems()) {
            auto r = dynamic_cast<const UHDM::ref_obj*>(el);
            if (!r || r->VpiName().empty()) return nullptr;
            const UHDM::class_defn* c = vhdl_protected_class_of(r->Actual_group());
            if (!c) return nullptr;
            // Each further element is a member variable of the previous object.
            if (cd) {
                bool member = false;
                for (auto mv : *cd->Variables())
                    if (mv == r->Actual_group() || mv->VpiName() == r->VpiName()) member = true;
                if (!member) return nullptr;
            }
            cd = c;
            path += (path.empty() ? "" : ".") + std::string(r->VpiName());
        }
        obj = path;
        return cd;
    }
    auto pr = dynamic_cast<const UHDM::ref_obj*>(prefix);
    if (!pr || !is_vhdl_source(pr)) return nullptr;
    auto cd = vhdl_protected_class_of(pr->Actual_group());
    if (cd) obj = std::string(pr->VpiName());
    return obj.empty() ? nullptr : cd;
}

static void vhdl_outer_vars_written_rec(const UHDM::any* st, std::set<std::string>& out,
                                        std::set<const UHDM::any*>& open, int depth, bool follow_methods) {
    if (!st || depth > 64) return;
    auto outer = [](const UHDM::any* a) {
        if (!dynamic_cast<const UHDM::variables*>(a)) return false;
        for (const UHDM::any* p = a->VpiParent(); p; p = p->VpiParent())
            if (dynamic_cast<const UHDM::task_func*>(p)) return false;
        return true;
    };
    auto rec = [&](const UHDM::any* x) { vhdl_outer_vars_written_rec(x, out, open, depth + 1, follow_methods); };
    switch (st->UhdmType()) {
        case UHDM::uhdmassignment: {
            const UHDM::any* l = any_cast<const UHDM::assignment*>(st)->Lhs();
            const UHDM::any* act = nullptr;
            if (auto r = dynamic_cast<const UHDM::ref_obj*>(l)) act = r->Actual_group();
            else if (auto b = dynamic_cast<const UHDM::bit_select*>(l)) act = b->Actual_group();
            else if (auto p = dynamic_cast<const UHDM::part_select*>(l)) act = p->Actual_group();
            else if (auto ip = dynamic_cast<const UHDM::indexed_part_select*>(l)) act = ip->Actual_group();
            if (act && outer(act)) out.insert(std::string(l->VpiName()));
            return;
        }
        case UHDM::uhdmbegin:
        case UHDM::uhdmnamed_begin: {
            auto stmts = st->UhdmType() == UHDM::uhdmbegin ? any_cast<const UHDM::begin*>(st)->Stmts()
                                                          : any_cast<const UHDM::named_begin*>(st)->Stmts();
            if (stmts) for (auto x : *stmts) rec(x);
            return;
        }
        case UHDM::uhdmif_stmt: rec(any_cast<const UHDM::if_stmt*>(st)->VpiStmt()); return;
        case UHDM::uhdmif_else: {
            auto ie = any_cast<const UHDM::if_else*>(st);
            rec(ie->VpiStmt());
            rec(ie->VpiElseStmt());
            return;
        }
        case UHDM::uhdmcase_stmt: {
            auto cs = any_cast<const UHDM::case_stmt*>(st);
            if (cs->Case_items()) for (auto it : *cs->Case_items()) rec(it->Stmt());
            return;
        }
        case UHDM::uhdmfor_stmt: rec(any_cast<const UHDM::for_stmt*>(st)->VpiStmt()); return;
        case UHDM::uhdmwhile_stmt: rec(any_cast<const UHDM::while_stmt*>(st)->VpiStmt()); return;
        case UHDM::uhdmrepeat: rec(any_cast<const UHDM::repeat*>(st)->VpiStmt()); return;
        case UHDM::uhdmdo_while: rec(any_cast<const UHDM::do_while*>(st)->VpiStmt()); return;
        case UHDM::uhdmtask_call: {
            // A procedure called from the body writes what ITS body writes.
            auto t = any_cast<const UHDM::task_call*>(st)->Task();
            if (t && t->Stmt() && open.insert(t).second) {
                rec(t->Stmt());
                open.erase(t);
            }
            return;
        }
        case UHDM::uhdmmethod_task_call: {
            // `c.increment;` on a protected object writes `c.<member>`.
            if (!follow_methods) return;
            auto mt = any_cast<const UHDM::method_task_call*>(st);
            std::string obj;
            auto t = mt->Task();
            if (!vhdl_protected_prefix_class(mt->Prefix(), obj) || !t || !t->Stmt() || !open.insert(t).second)
                return;
            std::set<std::string> inner;
            vhdl_outer_vars_written_rec(t->Stmt(), inner, open, depth + 1, follow_methods);
            open.erase(t);
            for (auto& m : inner) out.insert(obj + "." + m);
            return;
        }
        default: return;
    }
}

// The VARIABLES declared outside every subprogram (a VHDL process's
// variables) that the statements of a subprogram body ASSIGN, walked by
// statement structure only: a generic listener follows every reference out
// of the body and collected the variables of OTHER processes.
void vhdl_outer_vars_written(const UHDM::any* body, std::set<std::string>& out, bool follow_methods) {
    std::set<const UHDM::any*> open;
    vhdl_outer_vars_written_rec(body, out, open, 0, follow_methods);
}

// The outer variables (see above) assigned by the bodies of the VHDL
// functions CALLED in expression `e`: an assignment whose RHS is
// `step(d)` writes them as surely as its own LHS.
void vhdl_calls_outer_vars_written(const UHDM::any* e, std::set<std::string>& out) {
    struct Finder : public UHDM::UhdmListener {
        std::set<std::string>& out;
        explicit Finder(std::set<std::string>& o) : out(o) {}
        void enterFunc_call(const UHDM::func_call* const fc) override {
            auto f = fc->Function();
            if (f && f->Stmt() && is_vhdl_source(f)) vhdl_outer_vars_written(f->Stmt(), out);
        }
        // `t.m(...)` on a protected-type variable writes `t.<member>`.
        void enterMethod_func_call(const UHDM::method_func_call* const mc) override {
            std::string obj;
            if (!vhdl_protected_method_object(mc, obj)) return;
            std::set<std::string> members;
            vhdl_outer_vars_written(mc->Function()->Stmt(), members);
            for (auto& m : members) out.insert(obj + "." + m);
        }
    };
    Finder f(out);
    f.listenAny(e);
}

// Does VHDL subprogram `f`, or a subprogram it calls, reach state that
// exists only at simulation: an allocator (`new`) or a shared variable (a
// protected object's methods included)?  Its value is then not a function of its
// arguments, and elaboration cannot compute it (#2222).  VUnit's loggers are
// the case: `constant default_logger : logger_t := get_logger("default")`
// builds a tree of loggers in integer_vector_ptr storage (a protected
// shared variable); evaluated as a constant, get_logger's walk over the
// lineage never shrank and ended as "recurses without end" in 75 VUnit
// testbenches.  The std / ieee subprograms are left out: textio's `line` is
// an access type, and a ROM read from a file at elaboration is a constant.
namespace {
struct SimStateFinder : public UHDM::UhdmListener {
    bool found = false;
    void block(const UHDM::any* o) { visited.insert(o); }
    static bool library(const UHDM::task_func* f) {
        std::string_view full = f->VpiFullName();
        return full.substr(0, 4) == "std@" || full.substr(0, 5) == "ieee@";
    }
    // A shared variable: so marked, or a protected object of a package or
    // an architecture, which can only be a shared variable (Surelog does not
    // always mark it).  A process's protected variable is not.
    static bool shared(const UHDM::any* a) {
        auto v = dynamic_cast<const UHDM::variables*>(a);
        if (!v) return false;
        if (v->VhpiIsSharedP()) return true;
        const UHDM::any* p = v->VpiParent();
        return v->UhdmType() == UHDM::uhdmclass_var && p &&
               (p->UhdmType() == UHDM::uhdmpackage || p->UhdmType() == UHDM::uhdmmodule_inst);
    }
    // Only the subprogram bodies: not the design units they belong to.
    void enterModule_inst(const UHDM::module_inst* const o) override { block(o); }
    void enterPackage(const UHDM::package* const o) override { block(o); }
    void enterDesign(const UHDM::design* const o) override { block(o); }
    void enterClass_defn(const UHDM::class_defn* const o) override { block(o); }
    void enterInterface_inst(const UHDM::interface_inst* const o) override { block(o); }
    void enterGen_scope(const UHDM::gen_scope* const o) override { block(o); }
    void enterGen_scope_array(const UHDM::gen_scope_array* const o) override { block(o); }
    void enterFunction(const UHDM::function* const o) override { if (library(o)) block(o); }
    void enterTask(const UHDM::task* const o) override { if (library(o)) block(o); }
    void enterOperation(const UHDM::operation* const o) override {
        if (o->VpiOpType() == vpiVhdlNewOp) found = true;
    }
    // A reference: a shared variable is found; any other object declared
    // outside a subprogram (a signal, a generic, a constant of a package or
    // an architecture) is not entered.  Following it reached unrelated code:
    // in GhdlGna bug037, compute_blocks' loop index `i` is bound to a
    // generate parameter of the testbench, whose scope holds the
    // testbench's simulation calls, and the adder's own BLOCKS became X.
    static bool in_subprogram(const UHDM::any* a) {
        for (const UHDM::any* p = a ? a->VpiParent() : nullptr; p; p = p->VpiParent())
            if (dynamic_cast<const UHDM::task_func*>(p)) return true;
        return false;
    }
    void actual(const UHDM::any* a) {
        if (!a) return;
        if (shared(a)) found = true;
        else if (!in_subprogram(a)) block(a);
    }
    void enterRef_obj(const UHDM::ref_obj* const o) override { actual(o->Actual_group()); }
    void enterBit_select(const UHDM::bit_select* const o) override { actual(o->Actual_group()); }
    void enterPart_select(const UHDM::part_select* const o) override { actual(o->Actual_group()); }
    void enterIndexed_part_select(const UHDM::indexed_part_select* const o) override {
        actual(o->Actual_group());
    }
    void enterVar_select(const UHDM::var_select* const o) override { actual(o->Actual_group()); }
    void enterMethod_func_call(const UHDM::method_func_call* const o) override {
        if (auto r = dynamic_cast<const UHDM::ref_obj*>(o->Prefix()))
            if (shared(r->Actual_group())) found = true;
    }
    void enterMethod_task_call(const UHDM::method_task_call* const o) override {
        if (auto r = dynamic_cast<const UHDM::ref_obj*>(o->Prefix()))
            if (shared(r->Actual_group())) found = true;
    }
};
}  // namespace

static std::map<const UHDM::any*, bool> vhdl_sim_state_fn;

void vhdl_simulation_state_reset() { vhdl_sim_state_fn.clear(); }

bool vhdl_uses_simulation_state(const UHDM::task_func* f) {
    if (!f || !f->Stmt() || !is_vhdl_source(f) || SimStateFinder::library(f)) return false;
    auto it = vhdl_sim_state_fn.find(f);
    if (it != vhdl_sim_state_fn.end()) return it->second;
    SimStateFinder finder;
    finder.listenAny(f->Stmt());
    if (f->Variables())
        for (auto v : *f->Variables()) finder.listenAny(v);
    return vhdl_sim_state_fn[f] = finder.found;
}

// Generate a process block for a function call
RTLIL::Process* UhdmImporter::generate_function_process(const function* func_def, const std::string& func_name,
                                                        const std::vector<RTLIL::SigSpec>& args, RTLIL::Wire* result_wire,
                                                        const func_call* fc) {
    // The function's own localparams, as the other two inlining paths bind
    // them.  A local declared over one (`logic [UP_DOWN_VALUE_WIDTH-1:0] v;`)
    // is measured through a typespec that read_uhdm's elaborator SHARES
    // rather than clones per instance, and a shared typespec has no parent
    // chain back to this function -- so the binding has to come from here.
    FuncParamBind fpb_bind_(this, func_def);
    // Unconstrained-formal ranges are per call; a nested call must not leak
    // its own into this one's body, nor this one's out of it.
    struct FormalRangeScope {
        std::map<const UHDM::any*, std::pair<int, int>>& ref;
        std::map<const UHDM::any*, std::pair<int, int>> saved;
        explicit FormalRangeScope(std::map<const UHDM::any*, std::pair<int, int>>& r) : ref(r), saved(r) {}
        ~FormalRangeScope() { ref = saved; }
    } formal_range_scope_(unconstrained_formal_range_), formal_elem_range_scope_(unconstrained_formal_elem_range_);
    struct FormalDirScope {
        std::map<const UHDM::any*, int>& ref;
        std::map<const UHDM::any*, int> saved;
        explicit FormalDirScope(std::map<const UHDM::any*, int>& r) : ref(r), saved(r) {}
        ~FormalDirScope() { ref = saved; }
    } formal_dir_scope_(unconstrained_formal_dir_);
    struct FormalElemScope {
        std::map<const UHDM::any*, int>& ref;
        std::map<const UHDM::any*, int> saved;
        explicit FormalElemScope(std::map<const UHDM::any*, int>& r) : ref(r), saved(r) {}
        ~FormalElemScope() { ref = saved; }
    } formal_elem_scope_(unconstrained_formal_elem_w_), formal_string_scope_(unconstrained_string_formal_);
    // Create a unique process for this function call
    // Using incr_autoidx() for all temp wire numbering instead of local counter
    
    // Generate process name
    std::string proc_name;
    
    // Extract source location information
    std::string src_attr = fc ? get_src_attribute(fc) : get_src_attribute(func_def);
    std::string filename;
    int call_line = 1;

    // Parse the source attribute to extract filename and line number
    if (!src_attr.empty()) {
        size_t colon_pos = src_attr.find(':');
        if (colon_pos != std::string::npos) {
            filename = src_attr.substr(0, colon_pos);
            size_t dot_pos = src_attr.find('.', colon_pos);
            if (dot_pos != std::string::npos) {
                std::string line_str = src_attr.substr(colon_pos + 1, dot_pos - colon_pos - 1);
                call_line = std::stoi(line_str);
            }
        }
    }

    // Create temporary wires for function call context
    // Use Yosys global autoidx counter to match Verilog frontend naming
    // The Verilog frontend creates two contexts: one for the external result and one for internal wires
    std::string func_result_id = stringf("%s$func$%s:%d$%d", func_name.c_str(), filename.c_str(), call_line, incr_autoidx());
    std::string func_call_id = stringf("%s$func$%s:%d$%d", func_name.c_str(), filename.c_str(), call_line, incr_autoidx());

    // Use the call site line number for the process name (matching Verilog frontend)
    proc_name = stringf("$proc$%s:%d$%d", filename.c_str(), call_line, incr_autoidx());
    RTLIL::Process* proc = module->addProcess(RTLIL::escape_id(proc_name));
    
    // Add source attribute from function call location
    if (fc) {
        add_src_attribute(proc->attributes, fc);
    }
    
    // Create the root case for the process  
    proc->root_case = RTLIL::CaseRule();
    RTLIL::CaseRule* root_case = &proc->root_case;
    
    // Add placeholder empty assignments (the Verilog frontend does this for some reason)
    for (int i = 0; i < 5; i++) {
        root_case->actions.push_back(RTLIL::SigSig(RTLIL::SigSpec(), RTLIL::SigSpec()));
    }
    
    // Map function inputs to temporary wires
    std::map<std::string, RTLIL::SigSpec> input_mapping;
    std::vector<RTLIL::Wire*> arg_temp_wires;
    
    // Track local variable widths from function declaration
    std::map<std::string, int> local_var_widths;
    
    if (func_def->Io_decls() && !args.empty()) {
        int arg_idx = 0;
        for (auto io_decl : *func_def->Io_decls()) {
            if (arg_idx < args.size()) {
                std::string io_name = std::string(io_decl->VpiName());
                // Get the actual width from the parameter declaration, not from the argument
                int width = 32; // Default for integer
                
                // Check if this is an integer parameter
                if (io_decl->Typespec()) {
                    const ref_typespec* rts = io_decl->Typespec();
                    if (rts && rts->Actual_typespec()) {
                        const typespec* actual_ts = rts->Actual_typespec();
                        // Integer types are always 32-bit
                        if (actual_ts->UhdmType() == uhdminteger_typespec) {
                            width = 32;
                            if (mode_debug) {
                                uhdm_trace("UHDM: Function parameter %s is integer type, using width=32\n", io_name.c_str());
                            }
                        } else {
                            // For non-integer types, compute width from the formal parameter's typespec
                            int formal_width = get_width_from_typespec(actual_ts, current_instance);
                            // A VHDL UNCONSTRAINED vector formal (`v :
                            // std_logic_vector`, a vector type with no range)
                            // takes its width AND index range from the actual
                            // (#2023).  Measured from its rangeless type it was
                            // one bit, and `for i in v'range` could not unroll.
                            const auto* ult = dynamic_cast<const logic_typespec*>(actual_ts);
                            bool unconstrained = ult && ult->VpiVector() &&
                                                 (!ult->Ranges() || ult->Ranges()->empty()) &&
                                                 !ult->Elem_typespec() && is_vhdl_source(func_def);
                            // ... and a `bit_vector` one (a bit_typespec):
                            // `for i in str'range` did not run (#2213).
                            if (auto ubt = dynamic_cast<const bit_typespec*>(actual_ts);
                                ubt && ubt->VpiVector() && (!ubt->Ranges() || ubt->Ranges()->empty()) &&
                                is_vhdl_source(func_def))
                                unconstrained = true;
                            // An ARRAY formal of an unconstrained type
                            // (`x : t_arr` with `t_arr is array (natural
                            // range <>) of std_logic_vector`) takes the
                            // actual's bits, bounds and element width
                            // (#2167): measured from its type, it was one
                            // bit per element.
                            const auto* aat = dynamic_cast<const array_typespec*>(actual_ts);
                            const any* aact = (fc && fc->Tf_call_args() && arg_idx < (int)fc->Tf_call_args()->size())
                                                  ? (*fc->Tf_call_args())[arg_idx] : nullptr;
                            int al0 = 0, ar0 = 0;
                            bool arr_bound = false;
                            if (aat && is_vhdl_source(func_def) && (!aat->Ranges() || aat->Ranges()->empty()) &&
                                args[arg_idx].size() > 0 && aact) {
                                if (auto ps = dynamic_cast<const part_select*>(aact)) {
                                    bool sf = force_const_fold;
                                    force_const_fold = true;
                                    RTLIL::SigSpec a = ps->Left_range() ? import_expression(ps->Left_range()) : RTLIL::SigSpec();
                                    RTLIL::SigSpec b = ps->Right_range() ? import_expression(ps->Right_range()) : RTLIL::SigSpec();
                                    force_const_fold = sf;
                                    if (a.is_fully_const() && b.is_fully_const() && a.size() && b.size()) {
                                        al0 = a.as_const().as_int(true);
                                        ar0 = b.as_const().as_int(true);
                                        arr_bound = true;
                                    }
                                }
                                if (!arr_bound) arr_bound = attribute_prefix_range(aact, al0, ar0);
                                int cnt = std::abs(al0 - ar0) + 1;
                                if (arr_bound && args[arg_idx].size() % cnt != 0) arr_bound = false;
                            }
                            // A NULL actual (`variable n : ta(apple downto
                            // banana)`, NvcRegress null3): it has no
                            // elements, but its bounds and direction still
                            // answer `a'left`, `a'right` and `a'length` (0).
                            // Unbound, `encode(a'left)` read an empty
                            // operand (#2435).  Its width stays as it is: no
                            // index of a null array selects anything.
                            int nl = 0, nr = 0;
                            if (!arr_bound && aat && is_vhdl_source(func_def) &&
                                (!aat->Ranges() || aat->Ranges()->empty()) && aact &&
                                attribute_prefix_range(aact, nl, nr) && attribute_prefix_dir_ &&
                                (attribute_prefix_dir_ > 0 ? nl > nr : nl < nr)) {
                                unconstrained_formal_range_[io_decl] = {nl, nr};
                                unconstrained_formal_dir_[io_decl] = attribute_prefix_dir_;
                            }
                            if (arr_bound) {
                                width = args[arg_idx].size();
                                unconstrained_formal_range_[io_decl] = {al0, ar0};
                                unconstrained_formal_elem_w_[io_decl] = width / (std::abs(al0 - ar0) + 1);
                                int el = 0, er = 0;
                                if (vhdl_actual_elem_range(aact, el, er))
                                    unconstrained_formal_elem_range_[io_decl] = {el, er};
                            } else if (auto ust = dynamic_cast<const string_typespec*>(actual_ts);
                                       ust && (!ust->Ranges() || ust->Ranges()->empty()) &&
                                       is_vhdl_source(func_def) && args[arg_idx].size() >= 8 &&
                                       args[arg_idx].size() % 8 == 0) {
                                // An unconstrained STRING formal (`x :
                                // string`): as many characters as the actual,
                                // indexed as the actual is, or 1 to n (the
                                // index subtype POSITIVE: a literal, a
                                // concatenation).  Measured from its type it
                                // was one bit, and `for i in 1 to x'length`
                                // could not unroll (nvc concat5).
                                width = args[arg_idx].size();
                                int n = width / 8, l = 1, r = n, al, ar;
                                if (aact && attribute_prefix_range(aact, al, ar) && std::abs(al - ar) + 1 == n) {
                                    l = al;
                                    r = ar;
                                }
                                unconstrained_formal_range_[io_decl] = {l, r};
                                unconstrained_string_formal_[io_decl] = 8;
                            } else if (unconstrained && args[arg_idx].size() > 0) {
                                width = args[arg_idx].size();
                                int l = width - 1, r = 0;
                                const any* act = (fc && fc->Tf_call_args() && arg_idx < (int)fc->Tf_call_args()->size())
                                                     ? (*fc->Tf_call_args())[arg_idx] : nullptr;
                                int al, ar;
                                unconstrained_formal_dir_.erase(io_decl);
                                if (act && attribute_prefix_range(act, al, ar) && std::abs(al - ar) + 1 == width) {
                                    l = al;
                                    r = ar;
                                    if (attribute_prefix_dir_) unconstrained_formal_dir_[io_decl] = attribute_prefix_dir_;
                                }
                                unconstrained_formal_range_[io_decl] = {l, r};
                            } else if (formal_width > 0) {
                                width = formal_width;
                            } else {
                                width = args[arg_idx].size();
                            }
                            if (mode_debug) {
                                uhdm_trace("UHDM: Function parameter %s is not integer (type=%d), using formal width=%d\n",
                                    io_name.c_str(), actual_ts->UhdmType(), width);
                            }
                        }
                    } else {
                        // No actual typespec
                        width = args[arg_idx].size();
                        if (mode_debug) {
                            uhdm_trace("UHDM: Function parameter %s has no actual typespec, using arg width=%d\n", 
                                io_name.c_str(), width);
                        }
                    }
                } else {
                    // Fallback to argument width if no typespec
                    width = args[arg_idx].size();
                    if (mode_debug) {
                        uhdm_trace("UHDM: Function parameter %s has no typespec, using arg width=%d\n", 
                            io_name.c_str(), width);
                    }
                }
                
                int direction = io_decl->VpiDirection();
                if (direction == vpiRef) direction = vpiInout;   // a ref formal is copy-in / copy-out

                // UNPACKED-array formal (`logic [7:0] mat_a [8]`): the typespec
                // width is the ELEMENT width; the unpacked dims live on the
                // io_decl's Ranges().  Size the staged wire to the whole array
                // (elem0@LSB) and remember the geometry for `mat_a[j][i]` reads.
                int unp_elem_w = 0, unp_low = 0;
                if (io_decl->Ranges() && !io_decl->Ranges()->empty()) {
                    long long n = 1; bool ok = true; bool first = true;
                    for (auto rg : *io_decl->Ranges()) {
                        RTLIL::SigSpec l = import_expression(rg->Left_expr());
                        RTLIL::SigSpec r = import_expression(rg->Right_expr());
                        if (!l.is_fully_const() || !r.is_fully_const()) { ok = false; break; }
                        int li = l.as_const().as_int(), ri = r.as_const().as_int();
                        n *= (std::abs(li - ri) + 1);
                        if (first) { unp_low = std::min(li, ri); first = false; }
                    }
                    if (ok && n > 1 && width > 0) {
                        unp_elem_w = width;
                        width = (int)(width * n);
                    }
                }

                if (direction == vpiInput) {
                    // Input parameter - create temp wire and copy input value
                    std::string temp_name = stringf("$0\\%s.%s$%d",
                        func_call_id.c_str(), io_name.c_str(), incr_autoidx());
                    RTLIL::Wire* temp_wire = module->addWire(RTLIL::escape_id(temp_name), width);
                    if (unp_elem_w > 0) {
                        temp_wire->attributes[uid(RTLIL::escape_id("unpacked_elem_width"))] =
                            RTLIL::Const(unp_elem_w, 32);
                        temp_wire->attributes[uid(RTLIL::escape_id("unpacked_outer_low"))] =
                            RTLIL::Const(unp_low, 32);
                    }

                    // Add source attribute to temp wire
                    if (fc) {
                        add_src_attribute(temp_wire->attributes, fc);
                    }

                    arg_temp_wires.push_back(temp_wire);

                    // Add assignment from actual argument to temp wire.
                    // Sign-extend if the argument wire is signed, zero-extend otherwise.
                    RTLIL::SigSpec arg_val = args[arg_idx];
                    // A '{...}-folded PARAMETER table passed as the unpacked
                    // actual keeps its FIRST entry at the MSBs when the table's
                    // outer range is ascending (`localparam logic [7:0] A2X [8]`,
                    // aes_sbox_canright_pkg) — reverse the elements onto the
                    // elem0@LSB layout the formal uses.
                    if (unp_elem_w > 0 && arg_val.size() == width && fc &&
                        fc->Tf_call_args() && arg_idx < (int)fc->Tf_call_args()->size()) {
                        const any* ae = (*fc->Tf_call_args())[arg_idx];
                        const parameter* ap = nullptr;
                        if (ae && ae->VpiType() == vpiRefObj)
                            if (auto ag = any_cast<const ref_obj*>(ae)->Actual_group())
                                if (ag->UhdmType() == uhdmparameter)
                                    ap = any_cast<const parameter*>(ag);
                        bool tbl_asc = false;
                        if (ap && ap->Typespec() && ap->Typespec()->Actual_typespec())
                            if (auto ats = dynamic_cast<const array_typespec*>(
                                    ap->Typespec()->Actual_typespec()))
                                if (ats->Ranges() && !ats->Ranges()->empty()) {
                                    auto rg = (*ats->Ranges())[0];
                                    RTLIL::SigSpec l = import_expression(rg->Left_expr());
                                    RTLIL::SigSpec r = import_expression(rg->Right_expr());
                                    if (l.is_fully_const() && r.is_fully_const())
                                        tbl_asc = l.as_const().as_int() < r.as_const().as_int();
                                }
                        if (ap && tbl_asc && arg_val.is_fully_const()) {
                            int n = width / unp_elem_w;
                            RTLIL::SigSpec rev;
                            for (int k = n - 1; k >= 0; k--)
                                rev.append(arg_val.extract(k * unp_elem_w, unp_elem_w));
                            arg_val = rev;
                        }
                    }
                    // A CALL's result bound to an unconstrained array formal
                    // (`possum(rot(dv))`, #2400): an array value keeps its
                    // LEFT element at the low end, the formal its lowest
                    // index.  For a descending range the two differ.
                    if (is_vhdl_source(func_def) && fc && fc->Tf_call_args() &&
                        arg_idx < (int)fc->Tf_call_args()->size())
                        if (auto ic = dynamic_cast<const func_call*>((*fc->Tf_call_args())[arg_idx]))
                            if (auto cr = vhdl_call_result_range_.find(ic);
                                cr != vhdl_call_result_range_.end() && !cr->second.conflict)
                                if (auto fr = unconstrained_formal_range_.find(io_decl);
                                    fr != unconstrained_formal_range_.end() && fr->second.first > fr->second.second) {
                                    const int n = fr->second.first - fr->second.second + 1;
                                    auto few = unconstrained_formal_elem_w_.find(io_decl);
                                    const int ew = few != unconstrained_formal_elem_w_.end() ? few->second : 0;
                                    if (ew > 1 && n >= 2 && arg_val.size() == n * ew) {
                                        RTLIL::SigSpec rev;
                                        for (int k = n - 1; k >= 0; k--) rev.append(arg_val.extract(k * ew, ew));
                                        arg_val = rev;
                                    }
                                }
                    if (arg_val.size() < width) {
                        // Signed only when the actual IS a whole signed wire.
                        // A slice of one is a bit-/part-select or a packed
                        // array element, which is unsigned (LRM 11.8.1,
                        // 7.4.1): `f(a[1])` over `input signed [1:0][2:0] a`
                        // must zero-extend.  Testing the FIRST CHUNK's wire
                        // sign-extended it (slang#1154's popcount read 0).
                        bool is_signed_arg = arg_val.is_wire() && arg_val.as_wire()->is_signed;
                        arg_val.extend_u0(width, is_signed_arg);
                    } else if (arg_val.size() > width) {
                        arg_val = arg_val.extract(0, width);
                    }
                    root_case->actions.push_back(RTLIL::SigSig(temp_wire, arg_val));

                    // Map input parameter to temp wire for use in function body
                    input_mapping[io_name] = temp_wire;
                    // A CONSTANT argument the body never writes is that
                    // constant inside the body.  Mapped to the temp wire, the
                    // guard of a recursive function never folded: `if (exp >
                    // 0) pow = base * pow(base, exp - 1)` inlined both arms at
                    // every level down to the depth limit, twice per level --
                    // 2^21 inlinings, and read_uhdm never finished (sv-elab
                    // regress.sv r20).  With the constant the guard folds and
                    // the recursion stops where the source says.
                    if (arg_val.is_fully_const() && func_def->Stmt() &&
                        !function_body_writes_to(func_def->Stmt(), io_name))
                        input_mapping[io_name] = arg_val;
                } else if (direction == vpiOutput) {
                    // Output parameter - map directly to the output wire
                    // Assignments to this parameter in the function body will
                    // directly update the output wire
                    input_mapping[io_name] = args[arg_idx];
                    if (mode_debug) {
                        uhdm_trace("UHDM: Mapping output parameter %s to wire with width %d\n",
                            io_name.c_str(), width);
                    }
                } else if (direction == vpiInout) {
                    // Inout parameter - needs both input and output handling
                    // For now, treat like output
                    input_mapping[io_name] = args[arg_idx];
                }
                
                arg_idx++;
            }
        }
    }

    // A VHDL ALIAS of a formal (`alias av : std_logic_vector(v'length - 1
    // downto 0) is v;`) arrives as a function-local parameter whose
    // param_assign RHS names the io_decl.  It is the formal's bits under the
    // alias's own index range (GhdlSynth loop01: `av(i)` over
    // `av'reverse_range`).  Without it the name resolved to nothing and the
    // read failed -- or, before the formal took its actual's width, silently
    // read garbage.
    if (is_vhdl_source(func_def) && func_def->Param_assigns()) {
        for (auto pa : *func_def->Param_assigns()) {
            auto alias = dynamic_cast<const parameter*>(pa->Lhs());
            auto rhs = dynamic_cast<const ref_obj*>(pa->Rhs());
            if (!alias || !rhs || !rhs->Actual_group()) continue;
            auto formal = dynamic_cast<const io_decl*>(rhs->Actual_group());
            if (!formal) continue;
            std::string fname(formal->VpiName()), aname(alias->VpiName());
            auto fit = input_mapping.find(fname);
            if (aname.empty() || fit == input_mapping.end()) continue;
            const RTLIL::SigSpec fsig = fit->second;
            // An array formal's element width (#2167): the alias, or a
            // constant initialised from the formal, re-indexes ELEMENTS.
            int few = 1;
            if (auto fe = unconstrained_formal_elem_w_.find(formal); fe != unconstrained_formal_elem_w_.end())
                few = fe->second;
            // ... or its type's CONSTRAINED element (`type word_vector is
            // array (integer range <>) of bit_vector(7 downto 0)`; NvcUnit
            // issue324: `i_words(0)` was one bit).
            else if (formal->Typespec())
                if (auto fat = dynamic_cast<const array_typespec*>(formal->Typespec()->Actual_typespec());
                    fat && fat->Elem_typespec() && fat->Elem_typespec()->Actual_typespec() &&
                    !is_unconstrained_vector_ts(fat->Elem_typespec()->Actual_typespec())) {
                    int ew = get_width_from_typespec(fat->Elem_typespec()->Actual_typespec(), current_instance);
                    if (ew > 1 && fsig.size() % ew == 0) {
                        few = ew;
                        unconstrained_formal_elem_w_[formal] = ew;
                    }
                }
            const int n = fsig.size() / few;
            int l = n - 1, r = 0;
            if (auto fr = unconstrained_formal_range_.find(formal); fr != unconstrained_formal_range_.end()) {
                l = fr->second.first;
                r = fr->second.second;
            }
            // The alias's own subtype range, when it declares one that folds.
            const VectorOfrange* rs = nullptr;
            if (alias->Typespec() && alias->Typespec()->Actual_typespec()) {
                const typespec* ts = alias->Typespec()->Actual_typespec();
                if (auto lt = dynamic_cast<const logic_typespec*>(ts)) rs = lt->Ranges();
                else if (auto bt = dynamic_cast<const bit_typespec*>(ts)) rs = bt->Ranges();
                else if (auto at = dynamic_cast<const array_typespec*>(ts); at && few > 1) rs = at->Ranges();
            }
            if (rs && rs->size() == 1) {
                const range* r0 = (*rs)[0];
                RTLIL::SigSpec ls = r0->Left_expr() ? import_expression(r0->Left_expr(), &input_mapping) : RTLIL::SigSpec();
                RTLIL::SigSpec rr = r0->Right_expr() ? import_expression(r0->Right_expr(), &input_mapping) : RTLIL::SigSpec();
                if (ls.size() > 0 && rr.size() > 0 && ls.is_fully_const() && rr.is_fully_const()) {
                    int al = ls.as_const().as_int(true), ar = rr.as_const().as_int(true);
                    // `alias xa : t(0 to x'length - 1) is x` renames the WHOLE
                    // formal: a length that disagrees with the actual is a
                    // fold of x'length that missed this call's actual (a
                    // slice, #2362), not a sub-range.  Keep the declared left
                    // bound and direction over the actual's element count;
                    // skipping the alias failed the read ("Could not find
                    // wire 'xa'").
                    l = al;
                    r = (std::abs(al - ar) + 1 == n) ? ar : (al <= ar ? al + (n - 1) : al - (n - 1));
                }
            }
            input_mapping[aname] = fsig;
            unconstrained_formal_range_[alias] = {l, r};
            if (few > 1) unconstrained_formal_elem_w_[alias] = few;
            if (mode_debug)
                uhdm_trace("UHDM: VHDL alias %s of formal %s, range (%d, %d)\n", aname.c_str(), fname.c_str(), l, r);
        }
    }

    // Create temporary result wires with proper naming using autoidx
    std::string temp_result2_name = stringf("$0\\%s.$result$%d", 
        func_call_id.c_str(), incr_autoidx());
    std::string temp_result1_name = stringf("$1\\%s.$result$%d", 
        func_call_id.c_str(), incr_autoidx());
    
    RTLIL::Wire* temp_result2_wire = module->addWire(RTLIL::escape_id(temp_result2_name), result_wire->width);
    RTLIL::Wire* temp_result1_wire = module->addWire(RTLIL::escape_id(temp_result1_name), result_wire->width);
    
    // Add source attributes to these wires
    if (fc) {
        add_src_attribute(temp_result2_wire->attributes, fc);
        add_src_attribute(temp_result1_wire->attributes, fc);
    }
    
    // Add assignment chaining for results
    root_case->actions.push_back(RTLIL::SigSig(temp_result2_wire, temp_result1_wire));
    
    std::string temp_result_final_name = stringf("$0\\%s.$result$%d",
        func_result_id.c_str(), incr_autoidx());
    RTLIL::Wire* temp_result_final_wire = module->addWire(RTLIL::escape_id(temp_result_final_name), result_wire->width);
    
    // Add source attribute to final result wire
    if (fc) {
        add_src_attribute(temp_result_final_wire->attributes, fc);
    }
    
    root_case->actions.push_back(RTLIL::SigSig(temp_result_final_wire, temp_result1_wire));
    
    // Create the main function result wire (using func_result_id for proper source location)
    std::string result_var = stringf("%s.$result", func_result_id.c_str());
    RTLIL::Wire* func_result_wire = module->wire(RTLIL::escape_id(result_var));
    if (!func_result_wire) {
        func_result_wire = module->addWire(RTLIL::escape_id(result_var), result_wire->width);
    }
    
    // Prescan the function to identify which variables are used as return values
    std::set<std::string> return_vars;
    scan_for_return_variables(func_def->Stmt(), func_name, return_vars, func_def);
    
    // Check if the function actually assigns to its return value
    bool has_return_assignment = false;
    scan_for_direct_return_assignment(func_def->Stmt(), func_name, has_return_assignment);
    
    // If function doesn't assign to its return value, initialize result to 0
    // This prevents proc_init errors when called from initial blocks
    if (!has_return_assignment) {
        uhdm_trace("UHDM: Function %s doesn't assign to its return value, initializing to 0\n", func_name.c_str());
        root_case->actions.push_back(RTLIL::SigSig(temp_result1_wire, RTLIL::SigSpec(0, result_wire->width)));
    }
    
    // Always add the function name itself as a return variable
    // This handles direct assignments like fsm_function = IDLE
    input_mapping[func_name] = temp_result1_wire;
    uhdm_trace("UHDM: Mapping function name '%s' to result wire\n", func_name.c_str());
    
    // Also add any actual local variables that are assigned to the function name
    // The prescanning found these intermediate variables
    // We already filtered out input parameters in scan_for_return_variables
    for (const auto& var : return_vars) {
        // A local ACCUMULATED into (`result = result | x;`) must keep its OWN
        // wire: the alias binds it to the single result staging wire, so each
        // statement writes that wire and its own cell reads it back -- a
        // combinational loop once the clocked context suppresses the
        // current_comb_values threading that hides it in a comb call site.
        // Left aliased, NVDLA's Catapult-generated MUX1HOT_* helpers closed
        // 120 logic loops in NV_NVDLA_SDP_CORE_Y_cvt_core alone.  Without the
        // alias the ordinary SSA renaming in process_stmt_to_case applies and
        // the body's explicit `<func> = <local>` return assignment copies the
        // final value onto the result chain.
        if (func_def->Stmt() &&
            stmt_self_accumulates_name(func_def->Stmt(), var)) {
            uhdm_trace("UHDM: Return variable '%s' of %s is self-accumulated — "
                       "keeping its own wire instead of aliasing the result\n",
                       var.c_str(), func_name.c_str());
            continue;
        }
        input_mapping[var] = temp_result1_wire;
        uhdm_trace("UHDM: Mapping return variable '%s' to result wire for function %s\n",
            var.c_str(), func_name.c_str());
    }
    
    // Process the function body into switches
    int func_temp_counter = 0; // Not used anymore, kept for compatibility
    uhdm_trace("UHDM: Processing function body for %s\n", func_name.c_str());
    if (func_def->Stmt()) {
        uhdm_trace("UHDM: Function has statement of type %d\n", func_def->Stmt()->VpiType());
    } else {
        uhdm_trace("UHDM: Function has no statement body!\n");
    }
    
    // Expose the return struct typespec so process_stmt_to_case can map
    // `funcname.field = ...` (hier_path LHS) writes to the right result slice
    // (a struct-returning function like rp32's dec32 otherwise stays 0).
    const UHDM::struct_typespec* saved_ret_struct = current_func_return_struct_ts;
    current_func_return_struct_ts = nullptr;
    if (func_def->Return() && func_def->Return()->Typespec() &&
        func_def->Return()->Typespec()->Actual_typespec() &&
        func_def->Return()->Typespec()->Actual_typespec()->UhdmType() == uhdmstruct_typespec) {
        current_func_return_struct_ts = any_cast<const UHDM::struct_typespec*>(
            func_def->Return()->Typespec()->Actual_typespec());
    }
    // Measured AFTER the formals: a VHDL local sized by an unconstrained
    // formal's range (`variable ret : std_logic_vector(reg'range)`) needs
    // the actual's range in unconstrained_formal_range_ (#2030).  Measured
    // first, `reg'left` did not fold and `ret` was one bit.
    // Process local variables from function definition
    if (func_def->Variables()) {
        for (auto var : *func_def->Variables()) {
            std::string var_name = std::string(var->VpiName());
            int var_width = 1; // Default width
            
            // Check for integer variables (always 32-bit in Verilog)
            if (var->UhdmType() == uhdminteger_var) {
                var_width = 32;  // Integer variables are always 32-bit signed
            }
            // Try to get the actual width from the variable's typespec
            else if (var->UhdmType() == uhdmlogic_var) {
                const logic_var* lv = any_cast<const logic_var*>(var);
                if (lv && lv->Typespec()) {
                    const ref_typespec* rts = lv->Typespec();
                    if (rts && rts->Actual_typespec()) {
                        const typespec* actual_ts = rts->Actual_typespec();
                        // Check if it's a logic typespec with ranges
                        if (actual_ts->UhdmType() == uhdmlogic_typespec) {
                            const logic_typespec* lts = any_cast<const logic_typespec*>(actual_ts);
                            if (lts && lts->Ranges()) {
                                for (auto range : *lts->Ranges()) {
                                    // Need to evaluate range expressions with parameters available
                                    // Pass nullptr for input_mapping to use module parameters
                                    RTLIL::SigSpec left_sig = import_expression(any_cast<const expr*>(range->Left_expr()), nullptr);
                                    RTLIL::SigSpec right_sig = import_expression(any_cast<const expr*>(range->Right_expr()), nullptr);
                                    if (left_sig.is_fully_const() && right_sig.is_fully_const()) {
                                        int left_val = left_sig.as_int();
                                        int right_val = right_sig.as_int();
                                        var_width = std::abs(left_val - right_val) + 1;
                                        // A VHDL local's index range, for its
                                        // element selects: `variable ret :
                                        // std_logic_vector(inp'reverse_range)`
                                        // is ASCENDING, ret(i) at bit right - i
                                        // (#2030).
                                        if (lts->Ranges()->size() == 1 && is_vhdl_source(func_def))
                                            unconstrained_formal_range_[var] = {left_val, right_val};
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            
            // A VHDL `bit_vector(0 to 3)` local (a bit_var over a
            // bit_typespec): its index range, for its element selects, as for
            // a std_logic_vector local above -- without it every write
            // `r(i) := ..` to an ascending one landed on the mirrored bit.
            if (is_vhdl_source(func_def) && var->UhdmType() == uhdmbit_var)
                if (auto bv = any_cast<const bit_var*>(var); bv && bv->Typespec())
                    if (auto bts = dynamic_cast<const bit_typespec*>(bv->Typespec()->Actual_typespec()))
                        if (bts->Ranges() && bts->Ranges()->size() == 1) {
                            const range* r0 = (*bts->Ranges())[0];
                            RTLIL::SigSpec ls = r0->Left_expr() ? import_expression(r0->Left_expr(), nullptr)
                                                                : RTLIL::SigSpec();
                            RTLIL::SigSpec rs = r0->Right_expr() ? import_expression(r0->Right_expr(), nullptr)
                                                                 : RTLIL::SigSpec();
                            if (ls.is_fully_const() && rs.is_fully_const() && ls.size() && rs.size()) {
                                int lv = ls.as_const().as_int(true), rv = rs.as_const().as_int(true);
                                var_width = std::abs(lv - rv) + 1;
                                unconstrained_formal_range_[var] = {lv, rv};
                            }
                        }
            // A VHDL ARRAY local with a static range of its own
            // (`variable rv : integer_vector(1 to 3)`): its range, for element
            // writes, which are laid out from the LEFT bound at the low end
            // (#2205: rv(1) landed in slot 1 and rv(3) past the end).
            if (is_vhdl_source(func_def) && var->UhdmType() == uhdmarray_var &&
                !unconstrained_formal_range_.count(var))
                if (auto av = any_cast<const array_var*>(var); av) {
                    // ... declared on the variable, or by its named TYPE
                    // (`variable v : ivd`, ivd an `array (2 downto 0)`): a
                    // typed one's writes were 0-based, its reads by the range
                    // (#2414).
                    const VectorOfrange* rgs = av->Ranges();
                    if ((!rgs || rgs->empty()) && av->Typespec())
                        if (auto at = dynamic_cast<const array_typespec*>(av->Typespec()->Actual_typespec()))
                            rgs = at->Ranges();
                    if (rgs && rgs->size() == 1) {
                    const range* r0 = (*rgs)[0];
                    if (r0->Left_expr() && r0->Right_expr() && r0->Left_expr()->UhdmType() == uhdmconstant &&
                        r0->Right_expr()->UhdmType() == uhdmconstant) {
                        RTLIL::SigSpec ls = import_expression(r0->Left_expr(), nullptr);
                        RTLIL::SigSpec rs = import_expression(r0->Right_expr(), nullptr);
                        if (ls.is_fully_const() && rs.is_fully_const() && ls.size() && rs.size())
                            vhdl_local_array_range_[var] = {ls.as_const().as_int(true), rs.as_const().as_int(true)};
                    } else if (r0->Left_expr() && r0->Right_expr()) {
                        // ... or one taken from a FORMAL (`variable r :
                        // integer_vector(x'range)`, #2370): folded against
                        // this call, whose actual already gave x its range.
                        // As 0-based, r(1) .. r(3) landed one slot high and
                        // the caller read (0, 2, 4) for (2, 4, 6).
                        bool sf = force_const_fold;
                        force_const_fold = true;
                        RTLIL::SigSpec ls = import_expression(r0->Left_expr(), &input_mapping);
                        RTLIL::SigSpec rs = import_expression(r0->Right_expr(), &input_mapping);
                        force_const_fold = sf;
                        if (ls.is_fully_const() && rs.is_fully_const() && ls.size() && rs.size())
                            vhdl_local_array_range_[var] = {ls.as_const().as_int(true), rs.as_const().as_int(true)};
                    }
                    }
                }
            // A STRUCT / enum / packed-array-typed local (var->UhdmType() is
            // struct_var / enum_var / packed_array_var, none handled above)
            // fell through to the default width 1, so every field write and the
            // struct return collapsed to a single bit -> 0.  tlul's
            // extract_d2h_rsp_intg returns a `tl_d2h_rsp_intg_t` struct built
            // field-by-field; a 1-bit `payload` dropped opcode/size/error and
            // the whole D-channel integrity ECC computed over garbage.  Recover
            // the real width from the typespec.
            if (var_width <= 1) {
                int gw = get_width(var, current_instance);
                if (gw > var_width) var_width = gw;
            }
            // A VHDL `variable s : string(1 to 4) := "0123";` arrives with a
            // bare string typespec (the constraint is not kept): its
            // initializer is the only measure of it (#2030).
            if (var_width <= 1 && is_vhdl_source(func_def))
                if (auto v = dynamic_cast<const variables*>(var))
                    if (auto c = dynamic_cast<const constant*>(v->Expr()))
                        if (c->VpiConstType() == vpiStringConst && c->VpiSize() > var_width)
                            var_width = c->VpiSize();
            // A VHDL local of an UNCONSTRAINED array type with no initial
            // value: illegal unless the type is the function's named return
            // subtype (VHDL-2019 `function f(...) return r of unsigned is
            // variable t : r;`), whose constraint is the returned value's.
            // Surelog hands it over as the bare array type, so it measured
            // one bit and every write to it was truncated (#2109).
            if (var_width <= 1 && is_vhdl_source(func_def) && result_wire &&
                result_wire->width > 1)
                if (auto lv = dynamic_cast<const logic_var*>(var))
                    if (!lv->Expr() && lv->Typespec())
                        if (auto lts = dynamic_cast<const logic_typespec*>(
                                lv->Typespec()->Actual_typespec()))
                            if (lts->VpiVector() && (!lts->Ranges() || lts->Ranges()->empty()))
                                var_width = result_wire->width;
            // An ARRAY local initialised from an array formal of
            // unconstrained ELEMENTS (`variable n : t_arr(0 to x'length - 1)
            // := x;`, #2167): the element width is the formal's, the
            // range the local's own.
            if (auto av = dynamic_cast<const array_var*>(var); av && is_vhdl_source(func_def))
                if (auto ir = dynamic_cast<const ref_obj*>(av->Expr()))
                    if (auto fe = unconstrained_formal_elem_w_.find(ir->Actual_group());
                        fe != unconstrained_formal_elem_w_.end() && av->Ranges() && av->Ranges()->size() == 1) {
                        const range* r0 = (*av->Ranges())[0];
                        bool sf = force_const_fold;
                        force_const_fold = true;
                        RTLIL::SigSpec ls = r0->Left_expr() ? import_expression(r0->Left_expr(), &input_mapping) : RTLIL::SigSpec();
                        RTLIL::SigSpec rs = r0->Right_expr() ? import_expression(r0->Right_expr(), &input_mapping) : RTLIL::SigSpec();
                        force_const_fold = sf;
                        if (ls.is_fully_const() && rs.is_fully_const() && ls.size() && rs.size()) {
                            int lv = ls.as_const().as_int(true), rv = rs.as_const().as_int(true);
                            var_width = (std::abs(lv - rv) + 1) * fe->second;
                            unconstrained_formal_range_[var] = {lv, rv};
                            unconstrained_formal_elem_w_[var] = fe->second;
                            // ... and laid out as the formal it copies, its
                            // lowest index at the low end: its reads took
                            // that layout, but its element writes the
                            // local one (left bound low), so on a
                            // descending range `r(3) := r(3) + 1` wrote r(2)
                            // (found with #2400).
                            vhdl_local_array_range_.erase(var);
                        }
                    }
            local_var_widths[var_name] = var_width;
            if (mode_debug) {
                uhdm_trace("UHDM: Function %s local variable %s width=%d\n", 
                    func_name.c_str(), var_name.c_str(), var_width);
            }
        }
    }

    // Early-`return` guard: a taken return must kill every later statement
    // (later unrolled loop iterations included) — otherwise a priority
    // encoder like CVA6 miss_handler's get_victim_cl OR'd every match and a
    // bare `if (m[i]) return i;` loop returned the LAST match.  The 1-bit
    // ret_taken wire starts 0; return sets it; process_stmt_to_case chains
    // everything after a possibly-taken return behind `switch (ret_taken)
    // case 0`.
    // The flag is a pure SSA VALUE in input_mapping (NOT a wire): RTLIL
    // switch signals do not see in-process assignments, but this route
    // phi-merges input_mapping through if/else, so the value is correct at
    // every point and the chained guard switches read the mux network.
    bool have_ret_guard = stmt_contains_return(func_def->Stmt());
    if (have_ret_guard)
        input_mapping["$__ret_taken$"] = RTLIL::SigSpec(RTLIL::State::S0, 1);
    // Static state (LRM 6.21): `static int slot = 5;` in an automatic
    // function keeps its value across calls.  Back it with one module
    // register `\<fn>.<var>`; the body reads its current value and the
    // calling always_ff clocks the body's final value into it.
    std::vector<std::pair<RTLIL::Wire*, std::string>> static_regs;
    for (auto sv : function_static_state_vars(func_def)) {
        std::string vn(sv->VpiName());
        std::string rn = "\\" + func_name + "." + vn;
        RTLIL::Wire* reg = module->wire(rn);
        if (!reg) {
            int w = local_var_widths.count(vn) ? local_var_widths[vn] : get_width(sv, current_instance);
            reg = module->addWire(rn, w > 0 ? w : 32);
            add_src_attribute(reg->attributes, sv);
            RTLIL::Const init(0, reg->width);   // static int: 0 (LRM 6.8)
            // The initialiser is on the variable, or (Surelog) a declaration
            // assignment `slot = 5` at the head of the body whose LHS is the
            // variable object itself.
            const any* init_expr = sv->Expr();
            std::function<void(const any*)> find_init = [&](const any* st) {
                if (!st || init_expr) return;
                if (st->UhdmType() == uhdmassignment) {
                    auto as = any_cast<const assignment*>(st);
                    if (as->Lhs() && dynamic_cast<const UHDM::variables*>(as->Lhs()) &&
                        as->Lhs()->VpiName() == vn)
                        init_expr = as->Rhs();
                } else if (st->UhdmType() == uhdmbegin) {
                    auto b = any_cast<const begin*>(st);
                    if (b->Stmts()) for (auto x : *b->Stmts()) find_init(x);
                } else if (st->UhdmType() == uhdmnamed_begin) {
                    auto b = any_cast<const named_begin*>(st);
                    if (b->Stmts()) for (auto x : *b->Stmts()) find_init(x);
                }
            };
            find_init(func_def->Stmt());
            if (init_expr) {
                RTLIL::SigSpec iv = import_expression(any_cast<const expr*>(init_expr));
                if (iv.is_fully_const()) { init = iv.as_const(); init.resize(reg->width, RTLIL::State::S0); }
            }
            reg->attributes[ID::init] = init;
        }
        auto inf = static_state_inflight_.find(reg);
        input_mapping[vn] = inf != static_state_inflight_.end() ? inf->second : RTLIL::SigSpec(reg);
        static_regs.push_back({reg, vn});
    }
    // An AUTOMATIC local with an initializer (`variable p : std_logic :=
    // '0'`, every VHDL function variable) starts each call at that value.
    // Without it the first read of the local found no value ("Reference to
    // unknown signal: p", #2023) and the result was undriven.
    if (func_def->Variables())
        for (auto v : *func_def->Variables()) {
            std::string vn(v->VpiName());
            if (vn.empty() || input_mapping.count(vn) || !v->Expr()) continue;
            if (std::any_of(static_regs.begin(), static_regs.end(),
                            [&](const auto& sr) { return sr.second == vn; }))
                continue;
            RTLIL::SigSpec iv = import_expression(any_cast<const expr*>(v->Expr()), &input_mapping);
            if (iv.empty()) continue;
            int w = local_var_widths.count(vn) ? local_var_widths[vn] : iv.size();
            if (w > 0 && iv.size() != w) iv.extend_u0(w);
            // A temp wire, as every assignment to a local gets: the loop
            // accumulator logic treats the mapping as the local's target.
            RTLIL::Wire* tw = module->addWire(
                RTLIL::escape_id(stringf("$0\\%s.%s$%d", func_call_id.c_str(), vn.c_str(), incr_autoidx())),
                iv.size());
            if (fc) add_src_attribute(tw->attributes, fc);
            root_case->actions.push_back(RTLIL::SigSig(tw, iv));
            input_mapping[vn] = RTLIL::SigSpec(tw);
        }
    // An IMPURE VHDL function declared in a process may assign the
    // process's VARIABLES (`s := s xor a; return s;`): each such variable is
    // an implicit inout of the call.  It enters with the caller's in-flight
    // value and its final value is written back into the caller's active arm
    // below.  Without this the write went to a fresh function-local and the
    // variable never changed.
    std::vector<std::pair<RTLIL::Wire*, std::string>> outer_writes;
    // The write-back needs the caller's process (the comb-style body every
    // clocked VHDL process without an asynchronous reset takes).  Elsewhere
    // -- the async-reset sync path -- the writes would be dropped silently,
    // so refuse.
    if (!current_comb_process && is_vhdl_source(func_def) && func_def->Stmt()) {
        std::set<std::string> ow;
        vhdl_outer_vars_written(func_def->Stmt(), ow);
        if (!ow.empty() || !vhdl_method_seed_members_.empty())
            log_error("%s: VHDL subprogram '%s' assigns state outside itself (%s) in a process "
                      "the reader cannot thread it through yet (an asynchronous reset) (#2044)\n",
                      get_src_attribute(fc ? (const any*)fc : func_def).c_str(), func_name.c_str(),
                      ow.empty() ? "a protected type's state" : ow.begin()->c_str());
    }
    if (current_comb_process && is_vhdl_source(func_def) && func_def->Stmt()) {
        std::set<std::string> names, seeds;
        vhdl_outer_vars_written(func_def->Stmt(), names);
        seeds = names;
        for (auto& m : vhdl_method_seed_members_) seeds.insert(m);
        vhdl_method_seed_members_.clear();   // this call's, not a nested call's
        for (auto& vn : seeds) {
            if (input_mapping.count(vn) || local_var_widths.count(vn)) continue;
            RTLIL::Wire* w = name_map.count(vn) ? name_map[vn] : module->wire(RTLIL::escape_id(vn));
            if (!w) continue;
            // The in-flight value is kept under the WIRE's name (a protected
            // member `crcreg` is the wire `t.crcreg`).
            std::string wn = w->name.str();
            if (!wn.empty() && wn[0] == '\\') wn = wn.substr(1);
            RTLIL::SigSpec cur(w);
            if (auto rm = comb_read_map()) {
                auto it = rm->find(wn);
                if (it == rm->end()) it = rm->find(vn);
                if (it != rm->end() && it->second.size() == w->width) cur = it->second;
            }
            RTLIL::Wire* tw = module->addWire(
                RTLIL::escape_id(stringf("$0\\%s.%s$%d", func_call_id.c_str(), vn.c_str(), incr_autoidx())),
                w->width);
            if (fc) add_src_attribute(tw->attributes, fc);
            root_case->actions.push_back(RTLIL::SigSig(tw, cur));
            input_mapping[vn] = RTLIL::SigSpec(tw);
            if (names.count(vn)) outer_writes.push_back({w, vn});
        }
    }
    auto saved_static_vars = active_static_vars_;
    for (auto& [reg, vn] : static_regs) active_static_vars_.insert(vn);
    process_stmt_to_case(func_def->Stmt(), root_case, temp_result1_wire, input_mapping, func_name, func_temp_counter, func_call_id, local_var_widths);
    active_static_vars_ = saved_static_vars;
    for (auto& [w, vn] : outer_writes) {
        RTLIL::SigSpec val = input_mapping.count(vn) ? input_mapping[vn] : RTLIL::SigSpec();
        if (val.size() != w->width) continue;
        RTLIL::CaseRule* target = active_comb_case_ ? active_comb_case_ : &current_comb_process->root_case;
        RTLIL::SigSpec tgt = map_to_temp_wire(RTLIL::SigSpec(w));
        // Later wins: a case's actions run BEFORE its switches, so an
        // earlier write in an arm (`if sof then ok := t.clear; end if;`)
        // would otherwise override this one (`o <= t.add(d)`).
        remove_target_from_switches(target, tgt);
        target->actions.push_back(RTLIL::SigSig(tgt, val));
        if (in_always_ff_body_mode) {
            record_ff_blocking_write(RTLIL::SigSpec(w), val);
        } else {
            std::string sn = w->name.str();
            if (!sn.empty() && sn[0] == '\\') sn = sn.substr(1);
            current_comb_values[sn] = val;
        }
        uhdm_trace("UHDM: impure function %s writes back outer variable %s\n", func_name.c_str(), vn.c_str());
    }
    if (have_ret_guard) input_mapping.erase("$__ret_taken$");
    for (auto& [reg, vn] : static_regs) {
        RTLIL::SigSpec next = input_mapping.count(vn) ? input_mapping[vn] : RTLIL::SigSpec(reg);
        bool unconditional = true;
        for (const any* p = fc ? fc->VpiParent() : nullptr; p; p = p->VpiParent()) {
            int t = p->UhdmType();
            if (t == uhdmalways || t == uhdminitial || t == uhdmfinal_stmt) break;
            if (t == uhdmif_stmt || t == uhdmif_else || t == uhdmcase_stmt || t == uhdmcase_item ||
                t == uhdmfor_stmt || t == uhdmwhile_stmt || t == uhdmrepeat || t == uhdmforeach_stmt ||
                t == uhdmdo_while || t == uhdmforever_stmt ||
                (t == uhdmoperation && any_cast<const operation*>(p)->VpiOpType() == vpiConditionOp)) {
                unconditional = false;
                break;
            }
        }
        bool clocked = (in_always_ff_body_mode || in_always_ff_context) && !current_ff_clock_sig.empty();
        if (!clocked || !unconditional) {
            log_warning("%s: static variable '%s' of function '%s' keeps state across calls; "
                        "only an unconditional call from an always_ff is supported -- it is read "
                        "as its initial value here\n", get_src_attribute(fc ? (const any*)fc : func_def).c_str(),
                        vn.c_str(), func_name.c_str());
            continue;
        }
        static_state_inflight_[reg] = next;
        bool pos = current_ff_edges.empty() ? true : current_ff_edges.front().second;
        bool driven = false;
        for (auto c : module->cells())
            if (c->type == ID($dff) && c->hasPort(ID::Q) && c->getPort(ID::Q) == RTLIL::SigSpec(reg))
                { c->setPort(ID::D, next); driven = true; }
        if (!driven) {
            RTLIL::Cell* ff = module->addDff(NEW_ID, current_ff_clock_sig, next, reg, pos);
            if (fc) add_src_attribute(ff->attributes, fc);
        }
    }
    current_func_return_struct_ts = saved_ret_struct;

    // Create nosync wires for the function context (these get set to 'x)
    std::string result_wire_name = stringf("\\%s.$result", func_call_id.c_str());
    
    RTLIL::Wire* nosync_result = module->wire(RTLIL::escape_id(result_wire_name));
    if (!nosync_result) {
        nosync_result = module->addWire(RTLIL::escape_id(result_wire_name), result_wire->width);
        nosync_result->attributes[uid(RTLIL::escape_id("\\nosync"))] = RTLIL::Const(1);
        // Add source attribute
        if (fc) {
            add_src_attribute(nosync_result->attributes, fc);
        }
    }
    
    // Create nosync wires for output parameters only (input parameters don't need them)
    std::vector<RTLIL::Wire*> nosync_arg_wires;
    if (func_def->Io_decls()) {
        for (auto io_decl : *func_def->Io_decls()) {
            int direction = io_decl->VpiDirection();
            if (direction == vpiRef) direction = vpiInout;   // a ref formal is copy-in / copy-out
            // Skip input parameters - they don't need nosync wires with X assignments
            if (direction == vpiInput) {
                continue;
            }
            
            std::string io_name = std::string(io_decl->VpiName());
            std::string nosync_name = stringf("\\%s.%s", func_call_id.c_str(), io_name.c_str());
            
            // Determine width from the corresponding argument
            int width = 1;
            int idx = 0;
            for (auto io : *func_def->Io_decls()) {
                if (io == io_decl && idx < args.size()) {
                    width = args[idx].size();
                    break;
                }
                idx++;
            }
            
            RTLIL::Wire* nosync_wire = module->wire(RTLIL::escape_id(nosync_name));
            if (!nosync_wire) {
                nosync_wire = module->addWire(RTLIL::escape_id(nosync_name), width);
                nosync_wire->attributes[uid(RTLIL::escape_id("\\nosync"))] = RTLIL::Const(1);
                // Add source attribute
                if (fc) {
                    add_src_attribute(nosync_wire->attributes, fc);
                }
            }
            nosync_arg_wires.push_back(nosync_wire);
        }
    }
    
    // Create nosync wires for local variables
    std::vector<RTLIL::Wire*> nosync_local_wires;
    for (const auto& [var_name, var_width] : local_var_widths) {
        std::string nosync_name = stringf("\\%s.%s", func_call_id.c_str(), var_name.c_str());
        
        RTLIL::Wire* nosync_wire = module->wire(RTLIL::escape_id(nosync_name));
        if (!nosync_wire) {
            nosync_wire = module->addWire(RTLIL::escape_id(nosync_name), var_width);
            nosync_wire->attributes[uid(RTLIL::escape_id("\\nosync"))] = RTLIL::Const(1);
            // Add source attribute
            if (fc) {
                add_src_attribute(nosync_wire->attributes, fc);
            }
        }
        nosync_local_wires.push_back(nosync_wire);
    }
    
    // Add sync rule to update outputs (matching Verilog frontend exactly)
    RTLIL::SyncRule* sync = new RTLIL::SyncRule;
    sync->type = RTLIL::STa;  // Always
    
    // Main result assignment - only update the function result wire directly from temp result
    sync->actions.push_back(RTLIL::SigSig(func_result_wire, temp_result_final_wire));
    
    // Set nosync wires to 'x (matching Verilog frontend order exactly)
    sync->actions.push_back(RTLIL::SigSig(nosync_result, RTLIL::SigSpec(RTLIL::State::Sx, nosync_result->width)));
    // All argument nosync wires (including state)
    for (auto nosync_wire : nosync_arg_wires) {
        sync->actions.push_back(RTLIL::SigSig(nosync_wire, RTLIL::SigSpec(RTLIL::State::Sx, nosync_wire->width)));
    }
    // All local variable nosync wires
    for (auto nosync_wire : nosync_local_wires) {
        sync->actions.push_back(RTLIL::SigSig(nosync_wire, RTLIL::SigSpec(RTLIL::State::Sx, nosync_wire->width)));
    }
    
    proc->syncs.push_back(sync);
    
    // Connect the internal function result wire to the external result wire
    module->connect(result_wire, func_result_wire);
    
    return proc;
}


// Helper function to check if a function directly assigns to its return value
void UhdmImporter::scan_for_direct_return_assignment(const any* stmt, const std::string& func_name, 
                                                     bool& found) {
    if (!stmt || found) return;
    
    int type = stmt->UhdmType();
    switch(type) {
    case uhdmassignment: {
        const assignment* assign = any_cast<const assignment*>(stmt);
        if (assign && assign->Lhs()) {
            if (assign->Lhs()->UhdmType() == uhdmref_obj) {
                const ref_obj* lhs_ref = any_cast<const ref_obj*>(assign->Lhs());
                if (lhs_ref && std::string(lhs_ref->VpiName()) == func_name) {
                    found = true;
                    return;
                }
            }
        }
        break;
    }
    
    case uhdmbegin: {
        const begin* bg = any_cast<const begin*>(stmt);
        if (bg && bg->Stmts()) {
            for (auto s : *bg->Stmts()) {
                scan_for_direct_return_assignment(s, func_name, found);
                if (found) return;
            }
        }
        break;
    }
    
    case uhdmnamed_begin: {
        const named_begin* nbg = any_cast<const named_begin*>(stmt);
        if (nbg && nbg->Stmts()) {
            for (auto s : *nbg->Stmts()) {
                scan_for_direct_return_assignment(s, func_name, found);
                if (found) return;
            }
        }
        break;
    }
    
    case uhdmif_else: {
        const if_else* ie = any_cast<const if_else*>(stmt);
        if (ie) {
            if (ie->VpiStmt()) {
                scan_for_direct_return_assignment(ie->VpiStmt(), func_name, found);
            }
            if (!found && ie->VpiElseStmt()) {
                scan_for_direct_return_assignment(ie->VpiElseStmt(), func_name, found);
            }
        }
        break;
    }
    
    case uhdmcase_stmt: {
        const case_stmt* cs = any_cast<const case_stmt*>(stmt);
        if (cs && cs->Case_items()) {
            for (auto item : *cs->Case_items()) {
                const case_item* ci = any_cast<const case_item*>(item);
                if (ci && ci->Stmt()) {
                    scan_for_direct_return_assignment(ci->Stmt(), func_name, found);
                    if (found) return;
                }
            }
        }
        break;
    }
    
    case uhdmfor_stmt: {
        const for_stmt* fs = any_cast<const for_stmt*>(stmt);
        if (fs && fs->VpiStmt()) {
            scan_for_direct_return_assignment(fs->VpiStmt(), func_name, found);
        }
        break;
    }
    
    default:
        break;
    }
}

// Helper: does any assignment LHS inside `stmt` (recursively) target
// `var_name`?  Counts full-wire writes, bit-selects, part-selects, and
// indexed part-selects.  Used to decide whether a function parameter
// passed by value can be const-folded — if the body mutates it, the
// folded constant would be stale by the time the parameter is re-read.
std::vector<const UHDM::variables*> UhdmImporter::function_static_state_vars(const UHDM::function* f) {
    std::vector<const UHDM::variables*> out;
    if (!f || !f->VpiAutomatic() || !f->Variables() || !f->Stmt()) return out;
    for (auto v : *f->Variables()) {
        // Surelog flags an automatic UNPACKED ARRAY local on its element
        // variable, not on the array_var: `logic [1:0] sc[2];` in an
        // automatic function has no vpiAutomatic of its own, exactly like
        // `static logic [1:0] ks[2];`, and only the element (vpiReg) tells
        // them apart.  Reading the array_var alone backed every array local
        // of every automatic function with a static register (rggen's
        // get_hw_next_value.set_clear), whose 0 init then conflicted with
        // the X-initialised value the body actually computes.
        bool automatic = v->VpiAutomatic();
        if (!automatic && v->UhdmType() == uhdmarray_var) {
            auto av = any_cast<const array_var*>(v);
            if (av->Variables() && !av->Variables()->empty() &&
                av->Variables()->front()->VpiAutomatic())
                automatic = true;
        }
        if (!automatic && function_body_writes_to(f->Stmt(), std::string(v->VpiName())))
            out.push_back(v);
    }
    return out;
}

bool UhdmImporter::function_body_writes_to(const any* stmt, const std::string& var_name) {
    if (!stmt) return false;
    int type = stmt->UhdmType();
    switch (type) {
    case uhdmassignment: {
        const assignment* assign = any_cast<const assignment*>(stmt);
        if (assign && assign->Lhs()) {
            const any* lhs = assign->Lhs();
            std::string lhs_name;
            switch (lhs->UhdmType()) {
            case uhdmref_obj:
                lhs_name = std::string(any_cast<const ref_obj*>(lhs)->VpiName());
                break;
            case uhdmbit_select:
                lhs_name = std::string(any_cast<const bit_select*>(lhs)->VpiName());
                break;
            case uhdmpart_select:
                lhs_name = std::string(any_cast<const part_select*>(lhs)->VpiName());
                break;
            case uhdmindexed_part_select:
                lhs_name = std::string(
                    any_cast<const indexed_part_select*>(lhs)->VpiName());
                break;
            default:
                break;
            }
            if (lhs_name == var_name) return true;
        }
        return false;
    }
    case uhdmoperation: {
        // `v++` / `++v` / `v--` / `--v` as a statement writes v too (a
        // `for` body's `i++; continue;`, sv-elab#157).
        auto op = any_cast<const UHDM::operation*>(stmt);
        int t = op->VpiOpType();
        if ((t == vpiPostIncOp || t == vpiPreIncOp || t == vpiPostDecOp || t == vpiPreDecOp) &&
            op->Operands() && !op->Operands()->empty()) {
            const any* o = (*op->Operands())[0];
            if (!o->VpiName().empty() && std::string(o->VpiName()) == var_name) return true;
        }
        return false;
    }
    case uhdmbegin: {
        const begin* bg = any_cast<const begin*>(stmt);
        if (bg && bg->Stmts())
            for (auto s : *bg->Stmts())
                if (function_body_writes_to(s, var_name)) return true;
        return false;
    }
    case uhdmnamed_begin: {
        const named_begin* nbg = any_cast<const named_begin*>(stmt);
        if (nbg && nbg->Stmts())
            for (auto s : *nbg->Stmts())
                if (function_body_writes_to(s, var_name)) return true;
        return false;
    }
    case uhdmif_stmt: {
        const if_stmt* is = any_cast<const if_stmt*>(stmt);
        return is && is->VpiStmt() && function_body_writes_to(is->VpiStmt(), var_name);
    }
    case uhdmif_else: {
        const if_else* ie = any_cast<const if_else*>(stmt);
        if (!ie) return false;
        if (ie->VpiStmt() && function_body_writes_to(ie->VpiStmt(), var_name))
            return true;
        if (ie->VpiElseStmt() && function_body_writes_to(ie->VpiElseStmt(), var_name))
            return true;
        return false;
    }
    case uhdmcase_stmt: {
        const case_stmt* cs = any_cast<const case_stmt*>(stmt);
        if (cs && cs->Case_items())
            for (auto item : *cs->Case_items()) {
                const case_item* ci = any_cast<const case_item*>(item);
                if (ci && ci->Stmt() && function_body_writes_to(ci->Stmt(), var_name))
                    return true;
            }
        return false;
    }
    case uhdmfor_stmt: {
        const for_stmt* fs = any_cast<const for_stmt*>(stmt);
        return fs && fs->VpiStmt() && function_body_writes_to(fs->VpiStmt(), var_name);
    }
    case uhdmwhile_stmt: {
        const while_stmt* ws = any_cast<const while_stmt*>(stmt);
        return ws && ws->VpiStmt() && function_body_writes_to(ws->VpiStmt(), var_name);
    }
    case uhdmrepeat: {
        const repeat* rs = any_cast<const repeat*>(stmt);
        return rs && rs->VpiStmt() && function_body_writes_to(rs->VpiStmt(), var_name);
    }
    default:
        return false;
    }
}

// Helper function to scan a statement and find variables assigned to the function name
void UhdmImporter::scan_for_return_variables(const any* stmt, const std::string& func_name,
                                              std::set<std::string>& return_vars, const function* func_def) {
    if (!stmt) return;
    
    int type = stmt->UhdmType();
    switch(type) {
    case uhdmassignment: {
        const assignment* assign = any_cast<const assignment*>(stmt);
        if (assign && assign->Lhs() && assign->Rhs()) {
            // Check if LHS is the function name
            if (assign->Lhs()->UhdmType() == uhdmref_obj) {
                const ref_obj* lhs_ref = any_cast<const ref_obj*>(assign->Lhs());
                if (lhs_ref && std::string(lhs_ref->VpiName()) == func_name) {
                    // RHS is being assigned to function name - track what it is
                    // Track intermediate variables that are assigned to the function
                    if (assign->Rhs()->UhdmType() == uhdmref_obj) {
                        const ref_obj* rhs_ref = any_cast<const ref_obj*>(assign->Rhs());
                        if (rhs_ref) {
                            std::string var_name = std::string(rhs_ref->VpiName());
                            // Check if this is a local variable (not an input parameter)
                            // by seeing if it's NOT already in input_mapping
                            // Input parameters would have been mapped already
                            bool is_input_param = false;
                            if (func_def && func_def->Io_decls()) {
                                for (auto io : *func_def->Io_decls()) {
                                    if (std::string(io->VpiName()) == var_name) {
                                        is_input_param = true;
                                        break;
                                    }
                                }
                            }
                            
                            // Also check if this is a parameter (constant) 
                            // Parameters should not be treated as return variables
                            bool is_parameter = false;
                            
                            // Check if the ref_obj has Actual_group pointing to a parameter
                            if (rhs_ref->Actual_group() && rhs_ref->Actual_group()->VpiType() == vpiParameter) {
                                is_parameter = true;
                            }
                            // An ENUM CONSTANT (or any other constant) on the
                            // right of `f = X` is a VALUE, not a local the
                            // body stages the result in.  Aliasing it to the
                            // result wire turned every `pushpop_reg_length =
                            // RA_S0` of cv32e40x_pkg's register-list decoder
                            // into `result = result`: the function's result
                            // had no driver, `decode.registers_saved` read 0
                            // and the push/pop sequencer computed `sreg` from
                            // it (cv32e40x / cv32e40s sequencer, formal
                            // `differs`, co-sim PASS).  The parameter test
                            // above never saw it: the actual is an enum_const.
                            if (rhs_ref->Actual_group()) {
                                auto at = rhs_ref->Actual_group()->UhdmType();
                                if (at == uhdmenum_const || at == uhdmconstant ||
                                    at == uhdmparameter || at == uhdmtype_parameter)
                                    is_parameter = true;
                            }
                            if (!is_parameter) {
                                build_enum_const_map();
                                if (enum_const_values_.count(var_name)) is_parameter = true;
                            }
                            
                            // Also check module parameters
                            RTLIL::IdString param_id = uid(RTLIL::escape_id(var_name));
                            if (module && module->parameter_default_values.count(param_id)) {
                                is_parameter = true;
                            }
                            // `f2 = b;` where b is a MODULE signal (an input,
                            // a net, a module-level variable) is a plain read,
                            // not a result accumulator: a return variable is
                            // one the function DECLARES.  Taking the module
                            // signal as the return variable mapped it onto the
                            // result wire and left the inlined result undriven
                            // (YosysHQ/yosys#3327: `a = f1(); f1 = f2(); f2 =
                            // b;` gave `a` no driver at all).
                            bool is_module_signal = false;
                            if (!is_input_param && !is_parameter && rhs_ref->Actual_group()) {
                                const UHDM::any* act = rhs_ref->Actual_group();
                                bool declared_in_func = false;
                                if (func_def && func_def->Variables())
                                    for (auto fv : *func_def->Variables())
                                        if (fv == act || std::string(fv->VpiName()) == var_name) { declared_in_func = true; break; }
                                if (!declared_in_func && func_def && func_def->Return() &&
                                    std::string(func_def->Return()->VpiName()) == var_name)
                                    declared_in_func = true;
                                if (!declared_in_func) {
                                    int at = act->UhdmType();
                                    if (at == uhdmlogic_net || at == uhdmnet || at == uhdmarray_net ||
                                        at == uhdmpacked_array_net || at == uhdmstruct_net)
                                        is_module_signal = true;
                                    else if (auto pv = act->VpiParent())
                                        if (pv->UhdmType() == uhdmmodule_inst || pv->UhdmType() == uhdminterface_inst ||
                                            pv->UhdmType() == uhdmgen_scope || pv->UhdmType() == uhdmgen_scope_array ||
                                            pv->UhdmType() == uhdmpackage)
                                            is_module_signal = true;
                                }
                            }
                            if (is_module_signal) {
                                if (mode_debug)
                                    uhdm_trace("UHDM: Skipping module signal '%s' in function %s (not a return variable)\n",
                                        var_name.c_str(), func_name.c_str());
                            } else
                            if (!is_input_param && !is_parameter) {
                                return_vars.insert(var_name);
                                if (mode_debug) {
                                    uhdm_trace("UHDM: Found return variable '%s' for function %s\n", 
                                        var_name.c_str(), func_name.c_str());
                                }
                            } else if (is_parameter && mode_debug) {
                                uhdm_trace("UHDM: Skipping parameter '%s' in function %s (not a return variable)\n",
                                    var_name.c_str(), func_name.c_str());
                            }
                        }
                    }
                }
            }
        }
        break;
    }
    
    case uhdmbegin: {
        const begin* bg = any_cast<const begin*>(stmt);
        if (bg && bg->Stmts()) {
            for (auto s : *bg->Stmts()) {
                scan_for_return_variables(s, func_name, return_vars, func_def);
            }
        }
        break;
    }
    
    case uhdmnamed_begin: {
        const named_begin* nbg = any_cast<const named_begin*>(stmt);
        if (nbg && nbg->Stmts()) {
            for (auto s : *nbg->Stmts()) {
                scan_for_return_variables(s, func_name, return_vars, func_def);
            }
        }
        break;
    }
    
    case uhdmif_else: {
        const if_else* ie = any_cast<const if_else*>(stmt);
        if (ie) {
            if (ie->VpiStmt()) {
                scan_for_return_variables(ie->VpiStmt(), func_name, return_vars, func_def);
            }
            if (ie->VpiElseStmt()) {
                scan_for_return_variables(ie->VpiElseStmt(), func_name, return_vars, func_def);
            }
        }
        break;
    }
    
    case uhdmcase_stmt: {
        const case_stmt* cs = any_cast<const case_stmt*>(stmt);
        if (cs && cs->Case_items()) {
            for (auto item : *cs->Case_items()) {
                const case_item* ci = any_cast<const case_item*>(item);
                if (ci && ci->Stmt()) {
                    scan_for_return_variables(ci->Stmt(), func_name, return_vars, func_def);
                }
            }
        }
        break;
    }
    
    case uhdmfor_stmt: {
        const for_stmt* fs = any_cast<const for_stmt*>(stmt);
        if (fs && fs->VpiStmt()) {
            scan_for_return_variables(fs->VpiStmt(), func_name, return_vars, func_def);
        }
        break;
    }
    
    // Add other statement types as needed
    default:
        break;
    }
}


// New context-aware function processing implementation
UhdmImporter::FuncParamBind::FuncParamBind(UhdmImporter* i, const UHDM::task_func* f) : imp(i) {
    if (!f || !f->Param_assigns() || f->Param_assigns()->empty()) {
        // A function without its own parameters, called from inside one that
        // has them, must not see the caller's: push an empty frame.
        if (f && !imp->func_param_binds_.empty()) {
            imp->func_param_binds_.push_back({});
            pushed = true;
        }
        return;
    }
    std::map<std::string, RTLIL::SigSpec> m;
    if (imp->func_param_binding_.count(f)) {
        // Re-entered while its own parameter values are being computed: a
        // value that needs the function itself is not a constant here.
        imp->func_param_binds_.push_back(std::move(m));
        pushed = true;
        return;
    }
    imp->func_param_binding_.insert(f);
    // Values first, against the ENCLOSING bindings (an override may name an
    // outer parameter), then push.
    for (auto pa : *f->Param_assigns()) {
        if (!pa->Lhs() || !pa->Rhs()) continue;
        auto rhs = dynamic_cast<const UHDM::expr*>(pa->Rhs());
        if (!rhs) continue;
        // A value over a FORMAL (a VHDL `alias av : ... is v`, or `constant
        // n : integer := v'length`) is per call, bound by the inliner: read
        // here, outside any call, `v` was an unknown module signal and got a
        // fabricated 1-bit wire.
        std::function<bool(const UHDM::any*, int)> names_formal = [&](const UHDM::any* e, int d) -> bool {
            if (!e || d > 32) return false;
            if (auto r = dynamic_cast<const UHDM::ref_obj*>(e))
                return dynamic_cast<const UHDM::io_decl*>(r->Actual_group()) != nullptr;
            if (auto op = dynamic_cast<const UHDM::operation*>(e)) {
                if (op->Operands())
                    for (auto o : *op->Operands())
                        if (names_formal(o, d + 1)) return true;
                return false;
            }
            if (auto at = dynamic_cast<const UHDM::attribute_name*>(e))
                return names_formal(at->Prefix(), d + 1);
            // `constant size : natural := maximum(l'length, r'length)`.
            if (auto fc = dynamic_cast<const UHDM::tf_call*>(e)) {
                if (fc->Tf_call_args())
                    for (auto a : *fc->Tf_call_args())
                        if (names_formal(a, d + 1)) return true;
                return false;
            }
            // An aggregate element: `(others => init)` (#2226).
            if (auto tp = dynamic_cast<const UHDM::tagged_pattern*>(e))
                return names_formal(tp->Pattern(), d + 1);
            return false;
        };
        // ... or whose SUBTYPE does: `constant rv : myarray(25 to 25 + size
        // - 1)` measures by the call's `size` (#2226).
        std::function<bool(const UHDM::typespec*, int)> ts_names_formal =
            [&](const UHDM::typespec* ts, int d) -> bool {
            if (!ts || d > 8) return false;
            const UHDM::VectorOfrange* rs = nullptr;
            const UHDM::ref_typespec* elem = nullptr;
            if (auto at = dynamic_cast<const UHDM::array_typespec*>(ts)) { rs = at->Ranges(); elem = at->Elem_typespec(); }
            else if (auto lt = dynamic_cast<const UHDM::logic_typespec*>(ts)) { rs = lt->Ranges(); elem = lt->Elem_typespec(); }
            else if (auto bt = dynamic_cast<const UHDM::bit_typespec*>(ts)) rs = bt->Ranges();
            if (rs)
                for (auto r : *rs)
                    if (names_formal(r->Left_expr(), 0) || names_formal(r->Right_expr(), 0)) return true;
            return elem && ts_names_formal(elem->Actual_typespec(), d + 1);
        };
        if (names_formal(rhs, 0)) continue;
        if (auto lp = dynamic_cast<const UHDM::parameter*>(pa->Lhs()))
            if (lp->Typespec() && ts_names_formal(lp->Typespec()->Actual_typespec(), 0)) continue;
        RTLIL::SigSpec v = imp->import_expression(rhs);
        if (v.size() > 0 && v.is_fully_const())
            m[std::string(pa->Lhs()->VpiName())] = v;
    }
    imp->func_param_binding_.erase(f);
    imp->func_param_binds_.push_back(std::move(m));
    pushed = true;
}

RTLIL::SigSpec UhdmImporter::process_function_with_context(const function* func_def,
                                                          const std::vector<RTLIL::SigSpec>& args,
                                                          const func_call* call_site,
                                                          FunctionCallContext* parent_ctx) {
    FuncParamBind fpb_bind_(this, func_def);
    if (!func_def) {
        log_error("Function definition is null in process_function_with_context\n");
        return RTLIL::SigSpec();
    }
    
    std::string func_name = std::string(func_def->VpiName());
    
    // Check if all arguments are constant - if so, evaluate at compile time
    bool all_const = true;
    std::vector<RTLIL::Const> const_args;
    
    for (const auto& arg : args) {
        if (arg.is_fully_const()) {
            const_args.push_back(arg.as_const());
        } else {
            all_const = false;
            break;
        }
    }
    
    // An INTERFACE method reads the interface's members -- signals, not
    // constants -- so a call with no or only constant arguments must still
    // be inlined (`packet_if.pack()`, `packet_if.get_ack()`).
    if (all_const && func_def->VpiParent() &&
        func_def->VpiParent()->UhdmType() == uhdminterface_inst)
        all_const = false;
    // A function with static state returns a different value on each call.
    if (all_const && !function_static_state_vars(func_def).empty())
        all_const = false;
    // Nor one that reads or writes state outside itself: a VHDL protected
    // method or an impure function assigning its process's variables
    // (`t.initcrc4` has no argument at all).
    if (all_const && is_vhdl_source(func_def) && func_def->Stmt()) {
        std::set<std::string> ow;
        vhdl_outer_vars_written(func_def->Stmt(), ow);
        if (!ow.empty() || !vhdl_method_seed_members_.empty()) all_const = false;
    }
    if (all_const) {
        uhdm_trace("UHDM: Evaluating function %s at compile time (all arguments are constant)\n", func_name.c_str());
        std::map<std::string, RTLIL::Const> output_params;
        bool saved_hit = const_eval_hit_signal_;
        const_eval_hit_signal_ = false;
        const int xf0 = feval_x_folds_;
        RTLIL::Const result = evaluate_function_call(func_def, const_args, output_params);
        bool hit = const_eval_hit_signal_;
        const_eval_hit_signal_ = saved_hit || hit;
        // A fold that came out X, read in the netlist (#2305).
        if (!hit && feval_x_folds_ > xf0 && module && !force_const_fold && call_site && is_vhdl_source(call_site))
            return vhdl_xfold_value(result, call_site);
        if (!hit)
            return RTLIL::SigSpec(result);
        // The body read a SIGNAL: not a constant after all -- inline it.
        uhdm_trace("UHDM: function %s reads a signal; not folded\n", func_name.c_str());
        all_const = false;
    }

    // No module to inline into: a PACKAGE constant's value is evaluated with
    // module == nullptr (the direct call path has the same guard).  Reached
    // through a reference (import_ref_obj) to a deferred package constant,
    // inlining built its result wire in the null module -- SIGSEGV
    // (GhdlGna bug037 arith_addw_tb, PoC's config_private).  There is no
    // value to give it.
    if (!module) return RTLIL::SigSpec();

    // Create new context for this call
    FunctionCallContext ctx;
    ctx.function_name = func_name;
    ctx.instance_id = create_function_instance_id(func_name, call_site);
    ctx.arguments = args;
    ctx.call_site = call_site;
    ctx.func_def = func_def;
    ctx.call_depth = function_call_stack.getCallDepth(func_name);
    
    // A function nested in this one reads its formals up-level (see
    // vhdl_formal_binds_).
    struct FormalBindScope {
        std::map<const UHDM::any*, RTLIL::SigSpec>& ref; std::map<const UHDM::any*, RTLIL::SigSpec> saved;
        explicit FormalBindScope(std::map<const UHDM::any*, RTLIL::SigSpec>& r) : ref(r), saved(r) {}
        ~FormalBindScope() { ref = std::move(saved); }
    } formal_bind_scope_(vhdl_formal_binds_);
    // Track constant values for parameters
    if (func_def->Io_decls()) {
        int arg_idx = 0;
        for (auto io_decl : *func_def->Io_decls()) {
            if (arg_idx < args.size()) {
                if (is_vhdl_source(func_def)) vhdl_formal_binds_[io_decl] = args[arg_idx];
                std::string param_name = std::string(io_decl->VpiName());
                if (args[arg_idx].is_fully_const()) {
                    ctx.const_wire_values[param_name] = args[arg_idx].as_const();
                    uhdm_trace("UHDM: Parameter %s has constant value %s\n",
                        param_name.c_str(), args[arg_idx].as_const().as_string().c_str());
                }
                arg_idx++;
            }
        }
    }
    
    // Extract source location
    std::string src_attr = call_site ? get_src_attribute(call_site) : get_src_attribute(func_def);
    ctx.source_file = "";
    ctx.source_line = 1;
    
    if (!src_attr.empty()) {
        size_t colon_pos = src_attr.find(':');
        if (colon_pos != std::string::npos) {
            ctx.source_file = src_attr.substr(0, colon_pos);
            size_t dot_pos = src_attr.find('.', colon_pos);
            if (dot_pos != std::string::npos) {
                std::string line_str = src_attr.substr(colon_pos + 1, dot_pos - colon_pos - 1);
                ctx.source_line = std::stoi(line_str);
            }
        }
    }
    
    // Check for recursion
    if (function_call_stack.isRecursive(func_name)) {
        uhdm_trace("UHDM: Recursive call to function %s detected (depth=%d)\n", 
            func_name.c_str(), ctx.call_depth);
        
        // For recursive calls with non-constant arguments, we need to limit depth
        // to prevent infinite recursion during synthesis.
        // With constant-parameter tracking, the recursion terminates naturally
        // when the guard condition (e.g. exp > 0) evaluates to const-false.
        // Allow up to 20 levels; non-terminating calls beyond that return X.
        if (ctx.call_depth > 20) { // Limit recursion depth for synthesis
            uhdm_trace("UHDM: Reached maximum recursion depth for %s, returning undefined\n", func_name.c_str());
            
            // Get return width
            int ret_width = 32; // Default
            if (func_def->Return()) {
                ret_width = get_width(func_def->Return(), current_instance);
            }
            
            return RTLIL::SigSpec(RTLIL::State::Sx, ret_width); // Return undefined
        }
        
        return handle_recursive_call(ctx, parent_ctx);
    }
    
    // Push context onto stack
    if (!function_call_stack.push(ctx)) {
        log_error("Function call stack overflow for %s\n", func_name.c_str());
        return RTLIL::SigSpec();
    }
    
    // Generate process for this function instance
    generate_process_for_context(ctx);
    
    // Pop context from stack
    function_call_stack.pop();
    
    // Return the result wire
    if (ctx.result_wire) {
        return RTLIL::SigSpec(ctx.result_wire);
    }
    
    return RTLIL::SigSpec();
}

// Create unique instance ID for a function call
std::string UhdmImporter::create_function_instance_id(const std::string& func_name,
                                                      const func_call* call_site) {
    // Extract source location for unique naming
    std::string src_attr = call_site ? get_src_attribute(call_site) : "";
    std::string filename;
    int line = 1;

    if (!src_attr.empty()) {
        size_t colon_pos = src_attr.find(':');
        if (colon_pos != std::string::npos) {
            filename = src_attr.substr(0, colon_pos);
            size_t dot_pos = src_attr.find('.', colon_pos);
            if (dot_pos != std::string::npos) {
                std::string line_str = src_attr.substr(colon_pos + 1, dot_pos - colon_pos - 1);
                line = std::stoi(line_str);
            }
        }
    }

    // Generate unique instance ID
    return function_call_stack.generateInstanceId(func_name, filename, line, function_instance_counter++);
}

// Handle recursive function calls
RTLIL::SigSpec UhdmImporter::handle_recursive_call(FunctionCallContext& ctx,
                                                   FunctionCallContext* parent_ctx) {
    uhdm_trace("UHDM: Handling recursive call to %s (instance: %s)\n", 
        ctx.function_name.c_str(), ctx.instance_id.c_str());
    
    // Create a unique result wire for this recursive instance
    std::string result_wire_name = stringf("$func_%s_result_%d", 
                                           ctx.function_name.c_str(), 
                                           function_instance_counter++);
    int width = 32; // Default width, should be extracted from function definition
    
    // Get actual return width from function
    if (ctx.func_def && ctx.func_def->Return()) {
        width = get_width(ctx.func_def->Return(), current_instance);
    }
    
    ctx.result_wire = module->addWire(RTLIL::escape_id(result_wire_name), width);
    
    // Push context and generate process
    if (!function_call_stack.push(ctx)) {
        log_error("Stack overflow in recursive call to %s\n", ctx.function_name.c_str());
        return RTLIL::SigSpec(ctx.result_wire);
    }
    
    // Generate the process for this recursive instance
    generate_process_for_context(ctx);
    
    // Pop context
    function_call_stack.pop();
    
    return RTLIL::SigSpec(ctx.result_wire);
}

// A constrained vector typespec whose range bounds name nothing but constants
// and parameters -- `unsigned(3 downto 0)`, `std_logic_vector(W-1 downto 0)`,
// never `unsigned(x'range)` or a bound computed from a formal.
static bool vhdl_static_range_ts(const UHDM::typespec* ts) {
    // std_logic_vector / unsigned (logic_typespec) or bit_vector
    // (bit_typespec): `variable result : bit_vector(DATA_BITS-1 downto 0)`.
    const UHDM::VectorOfrange* rs = nullptr;
    if (auto lt = dynamic_cast<const UHDM::logic_typespec*>(ts)) rs = lt->Ranges();
    else if (auto bt = dynamic_cast<const UHDM::bit_typespec*>(ts)) rs = bt->Ranges();
    // ... or a constrained ARRAY (`constant one : integer_vector(0 to 0)`,
    // #2279).
    else if (auto at = dynamic_cast<const UHDM::array_typespec*>(ts)) rs = at->Ranges();
    if (!rs || rs->empty()) return false;
    std::function<bool(const UHDM::any*)> st = [&](const UHDM::any* e) -> bool {
        if (!e) return false;
        if (e->UhdmType() == UHDM::uhdmconstant) return true;
        if (auto r = dynamic_cast<const UHDM::ref_obj*>(e))
            return r->Actual_group() && r->Actual_group()->UhdmType() == UHDM::uhdmparameter;
        if (auto op = dynamic_cast<const UHDM::operation*>(e)) {
            if (!op->Operands()) return false;
            for (auto o : *op->Operands())
                if (!st(o)) return false;
            return true;
        }
        return false;
    };
    for (auto r : *rs)
        if (!st(r->Left_expr()) || !st(r->Right_expr())) return false;
    return true;
}

// The width of a VHDL function returning an unconstrained STRING when every
// `return` in its body is a string literal of one length (`if k = 0 then
// return "hello"; else return "world"; end if;`), else -1.  Sized as one
// bit, a selection of its value (`g(n)(1 to 2)`, Surelog #4492) was out of
// range and fell back to naming a wire after the text (GhdlSynth paren9).
static int vhdl_string_return_width(const UHDM::any* s, UhdmImporter* imp, bool& ok) {
    if (!s || !ok) return -1;
    switch (s->UhdmType()) {
    case UHDM::uhdmreturn_stmt: {
        auto c = dynamic_cast<const UHDM::constant*>(any_cast<const UHDM::return_stmt*>(s)->VpiCondition());
        std::string v = c ? std::string(c->VpiValue()) : std::string();
        if (v.compare(0, 7, "STRING:") != 0) { ok = false; return -1; }
        return int(v.size() - 7) * 8;
    }
    case UHDM::uhdmbegin:
    case UHDM::uhdmnamed_begin: {
        int w = -1;
        if (auto stmts = imp->begin_block_stmts(s))
            for (auto c : *stmts) {
                int cw = vhdl_string_return_width(c, imp, ok);
                if (cw > 0) {
                    if (w > 0 && w != cw) ok = false;
                    w = cw;
                }
            }
        return w;
    }
    case UHDM::uhdmif_stmt:
        return vhdl_string_return_width(any_cast<const UHDM::if_stmt*>(s)->VpiStmt(), imp, ok);
    case UHDM::uhdmif_else: {
        auto ie = any_cast<const UHDM::if_else*>(s);
        int a = vhdl_string_return_width(ie->VpiStmt(), imp, ok);
        int b = vhdl_string_return_width(ie->VpiElseStmt(), imp, ok);
        if (a > 0 && b > 0 && a != b) ok = false;
        return a > 0 ? a : b;
    }
    case UHDM::uhdmcase_stmt: {
        int w = -1;
        if (auto items = any_cast<const UHDM::case_stmt*>(s)->Case_items())
            for (auto ci : *items) {
                int cw = vhdl_string_return_width(ci->Stmt(), imp, ok);
                if (cw > 0) {
                    if (w > 0 && w != cw) ok = false;
                    w = cw;
                }
            }
        return w;
    }
    case UHDM::uhdmassignment:
    case UHDM::uhdmnull_stmt:
        return -1;
    default:
        ok = false;   // a loop, a call, ...: the length is not evident
        return -1;
    }
}

// The width of a VHDL function returning `string` whose every return is
// the same LOCAL `r : string(l to r)` (#2435): the local's range, folded
// with the formals bound to this call's constant actuals and the array /
// string formals' ranges taken from their actuals.  -1 when any return is
// something else or the range does not fold.
int UhdmImporter::vhdl_string_local_return_width(const UHDM::function* f,
                                                 const std::vector<RTLIL::SigSpec>& args,
                                                 const UHDM::tf_call* call) {
    const UHDM::variables* local = nullptr;
    bool ok = true;
    std::function<void(const UHDM::any*)> walk = [&](const UHDM::any* s) {
        if (!s || !ok) return;
        switch (s->UhdmType()) {
        case UHDM::uhdmreturn_stmt: {
            auto rr = dynamic_cast<const UHDM::ref_obj*>(any_cast<const UHDM::return_stmt*>(s)->VpiCondition());
            auto v = rr && rr->UhdmType() == UHDM::uhdmref_obj ? dynamic_cast<const UHDM::variables*>(rr->Actual_group())
                                                              : nullptr;
            if (!v || (local && local != v)) ok = false;
            local = v;
            return;
        }
        case UHDM::uhdmbegin:
        case UHDM::uhdmnamed_begin:
            if (auto stmts = begin_block_stmts(s))
                for (auto c : *stmts) walk(c);
            return;
        case UHDM::uhdmif_stmt:
            walk(any_cast<const UHDM::if_stmt*>(s)->VpiStmt());
            return;
        case UHDM::uhdmif_else:
            walk(any_cast<const UHDM::if_else*>(s)->VpiStmt());
            walk(any_cast<const UHDM::if_else*>(s)->VpiElseStmt());
            return;
        case UHDM::uhdmassignment:
        case UHDM::uhdmnull_stmt:
        case UHDM::uhdmimmediate_assert:
            return;
        default:
            ok = false;   // a loop, a case, a call: not followed
            return;
        }
    };
    walk(f->Stmt());
    if (!ok || !local || !local->Typespec()) return -1;
    auto st = dynamic_cast<const UHDM::string_typespec*>(local->Typespec()->Actual_typespec());
    if (!st || !st->Ranges() || st->Ranges()->size() != 1) return -1;
    const UHDM::range* r0 = (*st->Ranges())[0];
    if (!r0->Left_expr() || !r0->Right_expr()) return -1;
    std::map<std::string, RTLIL::SigSpec> binds;
    auto saved_range = unconstrained_formal_range_;
    auto saved_dir = unconstrained_formal_dir_;
    if (f->Io_decls()) {
        size_t k = 0;
        for (auto io : *f->Io_decls()) {
            if (k < args.size() && args[k].is_fully_const() && args[k].is_fully_def())
                binds[std::string(io->VpiName())] = args[k];
            const UHDM::any* act = (call && call->Tf_call_args() && k < call->Tf_call_args()->size())
                                       ? (*call->Tf_call_args())[k] : nullptr;
            int al = 0, ar = 0;
            if (act && attribute_prefix_range(act, al, ar)) {
                unconstrained_formal_range_[io] = {al, ar};
                // its direction too: `ta(apple downto banana)` is NULL
                if (attribute_prefix_dir_) unconstrained_formal_dir_[io] = attribute_prefix_dir_;
                else unconstrained_formal_dir_.erase(io);
            }
            k++;
        }
    }
    bool sf = force_const_fold;
    force_const_fold = true;
    func_param_binds_.push_back(binds);
    RTLIL::SigSpec l = import_expression(r0->Left_expr(), &binds);
    RTLIL::SigSpec r = import_expression(r0->Right_expr(), &binds);
    func_param_binds_.pop_back();
    force_const_fold = sf;
    unconstrained_formal_range_ = saved_range;
    unconstrained_formal_dir_ = saved_dir;
    if (!l.is_fully_const() || !r.is_fully_const() || !l.is_fully_def() || !r.is_fully_def() || !l.size() || !r.size())
        return -1;
    const int64_t lv = l.as_const().as_int(true), rv = r.as_const().as_int(true);
    // A null range (`1 to 0`) has no characters; UHDM's range keeps the
    // direction, so a descending one counts as null when left < right.
    const bool up = r0->VhpiIsUpP();
    const int64_t n = up ? rv - lv + 1 : lv - rv + 1;
    return n > 0 ? int(n) * 8 : -1;
}

int UhdmImporter::vhdl_unconstrained_return_width(const UHDM::function* f,
                                                  const std::vector<RTLIL::SigSpec>& args,
                                                  const UHDM::tf_call* call) {
    if (!f || !is_vhdl_source(f) || !f->Return() || !f->Return()->Typespec()) return -1;
    if (auto rt = f->Return()->Typespec()->Actual_typespec();
        rt && rt->UhdmType() == UHDM::uhdmstring_typespec) {
        // `return r;` of a local `r : string(1 to 2 + a'length)` (#2435):
        // its range folded under this call, the formals' ranges taken from
        // their actuals.
        if (int lw = vhdl_string_local_return_width(f, args, call); lw > 0) return lw;
        bool ok = true;
        int w = vhdl_string_return_width(f->Stmt(), this, ok);
        return ok && w > 0 ? w : -1;
    }
    // ... or of an unconstrained ARRAY type (`return integer_vector`, #2205).
    const auto* ret_arr = dynamic_cast<const UHDM::array_typespec*>(f->Return()->Typespec()->Actual_typespec());
    const bool ret_unc_array = ret_arr && (!ret_arr->Ranges() || ret_arr->Ranges()->empty());
    if (!is_unconstrained_vector_ts(f->Return()->Typespec()->Actual_typespec()) && !ret_unc_array) return -1;
    // What it RETURNS, when that is a constrained variable declared OUTSIDE
    // the function (a process variable, a protected body's state) seen
    // through bitwise operators: `return not r;` with `r :
    // std_logic_vector(5 downto 0)` was one bit, and `return crcreg;` (32
    // bits) took the width of its 4-bit argument.  A function-LOCAL sized by
    // a formal's range is left to the argument rule below.
    int w = -1;
    // The formals bound to their CONSTANT actuals: a recursion's width
    // (`rep(size, init)` returning `init & rep(size - 1, init)`, #2330)
    // follows from them, and so does the branch a `return` sits in.
    std::map<std::string, RTLIL::SigSpec> const_formals;
    if (f->Io_decls()) {
        size_t k = 0;
        for (auto io : *f->Io_decls()) {
            if (k < args.size() && args[k].is_fully_const() && args[k].is_fully_def())
                const_formals[std::string(io->VpiName())] = args[k];
            k++;
        }
    }
    // Only an expression over formals bound here and constants: importing
    // any other name (a formal with a run-time actual) fabricated a 1-bit
    // module wire for it.
    std::function<bool(const UHDM::any*)> foldable = [&](const UHDM::any* x) -> bool {
        if (!x) return false;
        if (x->UhdmType() == UHDM::uhdmconstant) return true;
        if (auto r = dynamic_cast<const UHDM::ref_obj*>(x)) {
            if (r->UhdmType() != UHDM::uhdmref_obj) return false;
            if (const_formals.count(std::string(r->VpiName()))) return true;
            return r->Actual_group() && r->Actual_group()->UhdmType() == UHDM::uhdmparameter;
        }
        if (auto op = dynamic_cast<const UHDM::operation*>(x)) {
            if (!op->Operands()) return false;
            for (auto o : *op->Operands())
                if (!foldable(o)) return false;
            return true;
        }
        return false;
    };
    auto fold_const = [&](const UHDM::any* x, RTLIL::SigSpec& v) -> bool {
        auto xe = dynamic_cast<const UHDM::expr*>(x);
        if (!xe || const_formals.empty() || !foldable(x)) return false;
        bool sf = force_const_fold;
        force_const_fold = true;
        // The formals of THIS call shadow an enclosing call's: import_ref_obj
        // reads the innermost parameter frame first, which an inlined VHDL
        // caller fills with its own constant formals (`size` = 3 one level
        // up), so `size - 1` here folded against the caller's `size` and a
        // recursion never reached its end (#2333).
        func_param_binds_.push_back(const_formals);
        v = import_expression(xe, &const_formals);
        func_param_binds_.pop_back();
        force_const_fold = sf;
        return v.size() > 0 && v.is_fully_const() && v.is_fully_def();
    };
    {
        // An UNCONSTRAINED formal is as wide as its actual (#2133: `return x
        // & '0'` returned x's width, the concatenation measured nothing).
        auto formal_actual_width = [&](std::string_view name) -> int {
            if (!f->Io_decls()) return -1;
            size_t k = 0;
            for (auto io : *f->Io_decls()) {
                if (std::string_view(io->VpiName()) == name) {
                    const UHDM::ref_typespec* rt = io->Typespec();
                    // ... and so is one of an unconstrained ARRAY type
                    // (`x : integer_vector`, `return x;` was one element, #2394).
                    const auto* fat = rt ? dynamic_cast<const UHDM::array_typespec*>(rt->Actual_typespec()) : nullptr;
                    const bool unc_arr = fat && (!fat->Ranges() || fat->Ranges()->empty());
                    if (rt && rt->Actual_typespec() && (is_unconstrained_vector_ts(rt->Actual_typespec()) || unc_arr) &&
                        k < args.size() && args[k].size() > 0)
                        return args[k].size();
                    return -1;
                }
                k++;
            }
            return -1;
        };
        std::function<int(const UHDM::any*)> ew = [&](const UHDM::any* e) -> int {
            if (!e) return -1;
            // `v(i)` of a formal of an ARRAY-of-vectors type: one element
            // (#2135, `return v(i)` measured as the whole array).
            if (e->VpiType() == vpiBitSelect && f->Io_decls()) {
                std::string_view bn = any_cast<const UHDM::bit_select*>(e)->VpiName();
                // A local that renames or copies a formal (`alias n :
                // t_arr(0 to x'length - 1) is x;`, `constant n : ... := x;`,
                // `variable n : ... := x;`) selects the formal's elements
                // (#2167).
                const UHDM::any* bag = any_cast<const UHDM::bit_select*>(e)->Actual_group();
                const UHDM::any* init = nullptr;
                if (auto v = dynamic_cast<const UHDM::variables*>(bag)) init = v->Expr();
                else if (auto p = dynamic_cast<const UHDM::parameter*>(bag); p && f->Param_assigns())
                    for (auto pa : *f->Param_assigns())
                        if (pa->Lhs() == p) init = pa->Rhs();
                if (auto ir = dynamic_cast<const UHDM::ref_obj*>(init))
                    if (auto fio = dynamic_cast<const UHDM::io_decl*>(ir->Actual_group())) bn = fio->VpiName();
                size_t k = 0;
                for (auto io : *f->Io_decls()) {
                    if (std::string_view(io->VpiName()) == bn && io->Typespec()) {
                        if (auto at = dynamic_cast<const UHDM::array_typespec*>(io->Typespec()->Actual_typespec()))
                            if (at->Elem_typespec() && at->Elem_typespec()->Actual_typespec()) {
                                const UHDM::typespec* ets = at->Elem_typespec()->Actual_typespec();
                                // An unconstrained ELEMENT type: the actual's
                                // width over the actual's length.
                                if (is_unconstrained_vector_ts(ets)) {
                                    const UHDM::any* act = (call && call->Tf_call_args() && k < call->Tf_call_args()->size())
                                                               ? (*call->Tf_call_args())[k] : nullptr;
                                    int al = 0, ar = 0;
                                    bool have = false;
                                    if (auto ps = dynamic_cast<const UHDM::part_select*>(act)) {
                                        bool sf = force_const_fold;
                                        force_const_fold = true;
                                        RTLIL::SigSpec a = ps->Left_range() ? import_expression(ps->Left_range()) : RTLIL::SigSpec();
                                        RTLIL::SigSpec b = ps->Right_range() ? import_expression(ps->Right_range()) : RTLIL::SigSpec();
                                        force_const_fold = sf;
                                        if (a.is_fully_const() && b.is_fully_const() && a.size() && b.size()) {
                                            al = a.as_const().as_int(true);
                                            ar = b.as_const().as_int(true);
                                            have = true;
                                        }
                                    } else if (act) {
                                        have = attribute_prefix_range(act, al, ar);
                                    }
                                    int cnt = std::abs(al - ar) + 1;
                                    if (have && k < args.size() && args[k].size() > 0 && args[k].size() % cnt == 0)
                                        return args[k].size() / cnt;
                                    return -1;
                                }
                                int ew = get_width_from_typespec(ets, current_instance);
                                if (ew > 0) return ew;
                            }
                        break;
                    }
                    k++;
                }
            }
            // A literal (`'0'`, `"01"`) is as wide as it is written.
            if (auto c = dynamic_cast<const UHDM::constant*>(e)) {
                int cs = c->VpiSize();
                return cs > 0 && cs <= 4096 ? cs : -1;
            }
            if (auto r = dynamic_cast<const UHDM::ref_obj*>(e)) {
                // A plain reference only: a bit / part select (both ref_obj
                // in UHDM) is narrower than its formal's actual.
                if (r->VpiType() == vpiRefObj)
                    if (int fw = formal_actual_width(r->VpiName()); fw > 0) return fw;
                const UHDM::any* a = r->Actual_group();
                if (!a) return -1;
                // A CONSTRAINED formal sizes it too (`mix(p, r) return p xor
                // ...` with `p : std_logic_vector(3 downto 0)`).
                if (auto io = dynamic_cast<const UHDM::io_decl*>(a)) {
                    const UHDM::ref_typespec* rt = io->Typespec();
                    if (!rt || !rt->Actual_typespec() || is_unconstrained_vector_ts(rt->Actual_typespec()))
                        return -1;
                    int g = get_width_from_typespec(rt->Actual_typespec(), current_instance);
                    return g > 0 ? g : -1;
                }
                // A VALUE GENERIC of an unconstrained array type on a
                // generic subprogram instance (`function id1 is new gid
                // generic map (init => to_unsigned(5, 4))`, #2339): as wide
                // as its actual, the instance's param_assign.  Measured by
                // its type it was one bit.
                // Only an actual over constants: a function-LOCAL constant
                // (`constant rv : t(...) := (others => init)`) is a
                // param_assign too, and importing its value outside the
                // call fabricated a wire for the formal it names.
                std::function<bool(const UHDM::any*)> names_formal = [&](const UHDM::any* x) -> bool {
                    if (!x) return false;
                    if (auto rr = dynamic_cast<const UHDM::ref_obj*>(x))
                        return !rr->Actual_group() || rr->Actual_group()->UhdmType() == UHDM::uhdmio_decl ||
                               dynamic_cast<const UHDM::variables*>(rr->Actual_group());
                    if (auto op = dynamic_cast<const UHDM::operation*>(x)) {
                        if (op->Operands())
                            for (auto o : *op->Operands())
                                if (names_formal(o)) return true;
                        return false;
                    }
                    if (auto tp = dynamic_cast<const UHDM::tagged_pattern*>(x)) return names_formal(tp->Pattern());
                    if (auto fc = dynamic_cast<const UHDM::tf_call*>(x)) {
                        if (fc->Tf_call_args())
                            for (auto o : *fc->Tf_call_args())
                                if (names_formal(o)) return true;
                    }
                    return false;
                };
                if (a->UhdmType() == UHDM::uhdmparameter && f->Param_assigns())
                    for (auto pa : *f->Param_assigns())
                        if (pa->Lhs() == a && pa->Rhs() && !names_formal(pa->Rhs())) {
                            bool sf = force_const_fold;
                            force_const_fold = true;
                            RTLIL::SigSpec gv = import_expression(any_cast<const UHDM::expr*>(pa->Rhs()));
                            force_const_fold = sf;
                            if (gv.size() > 0 && gv.is_fully_const()) return gv.size();
                            break;
                        }
                // ... or a formal reached through the function's own object
                // for it (Surelog binds `p` in the body to a variable, not to
                // the io_decl).
                if (f->Io_decls())
                    for (auto io : *f->Io_decls())
                        if (std::string_view(io->VpiName()) == std::string_view(r->VpiName())) {
                            const UHDM::ref_typespec* rt = io->Typespec();
                            if (!rt || !rt->Actual_typespec() ||
                                is_unconstrained_vector_ts(rt->Actual_typespec()))
                                return -1;
                            int g = get_width_from_typespec(rt->Actual_typespec(), current_instance);
                            return g > 0 ? g : -1;
                        }
                // A function-LOCAL counts only when its range is static
                // (`variable v : unsigned(3 downto 0)`): `return v;` was one
                // bit (#2107).  One sized by a formal's range is left to the
                // argument rule below.
                bool local = false;
                for (const UHDM::any* p = a->VpiParent(); p; p = p->VpiParent())
                    if (dynamic_cast<const UHDM::task_func*>(p)) { local = true; break; }
                auto ex = dynamic_cast<const UHDM::expr*>(a);
                // A local ARRAY with a static range of its own
                // (`variable rv : integer_vector(1 to 3)`, the range on the
                // array_var): `return rv;` was one element (#2205).
                if (auto av = dynamic_cast<const UHDM::array_var*>(a); av && local && ret_unc_array) {
                    bool st = av->Ranges() && !av->Ranges()->empty();
                    if (st)
                        for (auto rg : *av->Ranges())
                            if (!rg->Left_expr() || !rg->Right_expr() ||
                                rg->Left_expr()->UhdmType() != UHDM::uhdmconstant ||
                                rg->Right_expr()->UhdmType() != UHDM::uhdmconstant)
                                st = false;
                    if (!st) return -1;
                    int g = get_width(a, current_instance);
                    return g > 0 ? g : -1;
                }
                // A local ARRAY whose range the FORMALS give (`constant rv :
                // integer_vector(0 to size - 1)`, #2280): evaluate the range
                // with each formal bound to its constant argument.
                if (local && ex && ex->Typespec())
                    if (auto lat = dynamic_cast<const UHDM::array_typespec*>(ex->Typespec()->Actual_typespec());
                        lat && lat->Ranges() && lat->Ranges()->size() == 1 && lat->Elem_typespec() &&
                        lat->Elem_typespec()->Actual_typespec() && f->Io_decls()) {
                        std::map<std::string, RTLIL::SigSpec> fm;
                        std::map<std::string, RTLIL::Const> fc;
                        size_t k = 0;
                        for (auto io : *f->Io_decls()) {
                            if (k < args.size() && args[k].is_fully_const()) {
                                fm[std::string(io->VpiName())] = args[k];
                                fc[std::string(io->VpiName())] = args[k].as_const();
                            }
                            k++;
                        }
                        // The element under the same formals: an element
                        // type sized by one (`bit_vector(dataw - 1 downto
                        // 0)`, nvc issue94) measured by its type alone
                        // fabricated a 1-bit module wire for `dataw` and
                        // came out one bit wide.
                        int ew = vhdl_eval_type_width(lat->Elem_typespec()->Actual_typespec(), fc);
                        if (ew <= 0) ew = get_width_from_typespec(lat->Elem_typespec()->Actual_typespec(), current_instance);
                        // `return y(i)`: ONE element of the local, not the
                        // whole array (it measured 5 x 1 bits for 6).
                        if (e->VpiType() == vpiBitSelect) return ew > 0 ? ew : -1;
                        const UHDM::range* r0 = (*lat->Ranges())[0];
                        bool sf = force_const_fold;
                        force_const_fold = true;
                        RTLIL::SigSpec lv = r0->Left_expr() ? import_expression(r0->Left_expr(), &fm) : RTLIL::SigSpec();
                        RTLIL::SigSpec rv = r0->Right_expr() ? import_expression(r0->Right_expr(), &fm) : RTLIL::SigSpec();
                        force_const_fold = sf;
                        if (lv.is_fully_const() && rv.is_fully_const() && lv.size() && rv.size() && ew > 0) {
                            int n = std::abs(lv.as_const().as_int(true) - rv.as_const().as_int(true)) + 1;
                            return n * ew;
                        }
                    }
                // A local over ANOTHER object's range (`variable res :
                // m'element`, which Surelog gives `m(m'left)'left to
                // m(m'left)'right`, #2402): as wide as that object -- an
                // element of an array formal through the bit-select rule.
                if (local && ex && ex->Typespec()) {
                    const UHDM::VectorOfrange* lrg = nullptr;
                    if (auto bt = dynamic_cast<const UHDM::bit_typespec*>(ex->Typespec()->Actual_typespec())) lrg = bt->Ranges();
                    else if (auto lt = dynamic_cast<const UHDM::logic_typespec*>(ex->Typespec()->Actual_typespec())) lrg = lt->Ranges();
                    if (lrg && lrg->size() == 1) {
                        auto la = dynamic_cast<const UHDM::attribute_name*>((*lrg)[0]->Left_expr());
                        auto ra = dynamic_cast<const UHDM::attribute_name*>((*lrg)[0]->Right_expr());
                        auto bound = [](const UHDM::attribute_name* at) {
                            if (!at) return false;
                            std::string_view n = at->VpiName();
                            return n == "left" || n == "right" || n == "high" || n == "low";
                        };
                        if (bound(la) && bound(ra) && la->Prefix() && ra->Prefix() &&
                            la->Prefix()->VpiType() == vpiBitSelect && ra->Prefix()->VpiType() == vpiBitSelect &&
                            std::string_view(la->Prefix()->VpiName()) == std::string_view(ra->Prefix()->VpiName()))
                            if (int pw = ew(la->Prefix()); pw > 0) return pw;
                    }
                }
                // A local of `x'subtype` (or another range-less type) with an
                // initial value is as wide as that value (#2339's gsum:
                // `variable rv : init'subtype := init;`).
                if (local && (!ex || !ex->Typespec() ||
                              !vhdl_static_range_ts(ex->Typespec()->Actual_typespec()))) {
                    if (auto lv = dynamic_cast<const UHDM::variables*>(a); lv && lv->Expr() && lv->Expr() != e)
                        return ew(lv->Expr());
                    return -1;
                }
                if (!ex || !ex->Typespec() || is_unconstrained_vector_ts(ex->Typespec()->Actual_typespec()))
                    return -1;
                // A constant (`return M;`) by its declared type: get_width()
                // of a parameter does not measure it.
                int g = a->UhdmType() == UHDM::uhdmparameter
                            ? get_width_from_typespec(ex->Typespec()->Actual_typespec(), current_instance)
                            : get_width(a, current_instance);
                return g > 0 ? g : -1;
            }
            // A CALL returned as the value (`return g(v);`, #2330): the
            // callee's width -- its declared one when constrained, else
            // measured the same way against the call's actuals.  A call of
            // the function itself (recursion) is not sized here.
            if (auto fc = dynamic_cast<const UHDM::func_call*>(e)) {
                const UHDM::function* g = fc->Function();
                // An IEEE / Synopsys conversion sized by its LAST argument
                // (`to_unsigned(x, 8)`, `resize(v, 12)`,
                // `conv_std_logic_vector(i, 4)`): the reader converts these
                // by name, it never inlines their bodies, so their width is
                // that argument (#2375: `return std_logic_vector(
                // to_unsigned(character'pos(ch), 8));` was one bit).
                if (g && is_ieee_subprogram(g) && fc->Tf_call_args() && fc->Tf_call_args()->size() == 2) {
                    std::string gn(g->VpiName());
                    for (auto& ch : gn) ch = (char)std::tolower((unsigned char)ch);
                    if (gn == "to_unsigned" || gn == "to_signed" || gn == "resize" ||
                        gn == "conv_std_logic_vector" || gn == "conv_unsigned" || gn == "conv_signed" ||
                        gn == "ext" || gn == "sxt") {
                        RTLIL::SigSpec nv;
                        const UHDM::any* sa = (*fc->Tf_call_args())[1];
                        // A literal or a design constant folds on its own;
                        // fold_const needs constant formals to bind.
                        bool fk = false;
                        if (auto se = dynamic_cast<const UHDM::expr*>(sa); se && foldable(sa)) {
                            bool sf = force_const_fold;
                            force_const_fold = true;
                            nv = import_expression(se, const_formals.empty() ? nullptr : &const_formals);
                            force_const_fold = sf;
                            fk = nv.size() > 0 && nv.is_fully_const() && nv.is_fully_def();
                        }
                        if (fk && nv.size() > 0 && nv.size() <= 64) {
                            int64_t n = nv.as_const().as_int(true);
                            return n > 0 && n <= 4096 ? int(n) : -1;
                        }
                        return -1;
                    }
                }
                if (!g || !g->Return() || !g->Return()->Typespec()) return -1;
                const UHDM::typespec* grt = g->Return()->Typespec()->Actual_typespec();
                auto gat = dynamic_cast<const UHDM::array_typespec*>(grt);
                bool g_unc = is_unconstrained_vector_ts(grt) ||
                             (gat && (!gat->Ranges() || gat->Ranges()->empty())) ||
                             (grt && grt->UhdmType() == UHDM::uhdmstring_typespec);
                if (!g_unc) {
                    int gw = get_width_from_typespec(grt, current_instance);
                    return gw > 0 ? gw : -1;
                }
                static int depth = 0;
                if (depth > 64) return -1;
                std::vector<RTLIL::SigSpec> gargs;
                bool all_const = true;
                if (fc->Tf_call_args())
                    for (auto a : *fc->Tf_call_args()) {
                        RTLIL::SigSpec cv;
                        if (fold_const(a, cv)) { gargs.push_back(cv); continue; }
                        all_const = false;
                        int aw = ew(a);
                        gargs.push_back(aw > 0 ? RTLIL::SigSpec(RTLIL::State::Sx, aw) : RTLIL::SigSpec());
                    }
                // A recursion is sized only when its arguments fold, so the
                // branch that ends it can be told apart -- or when some do
                // and the others have a width (a run-time `init` next to a
                // constant `size`, #2333): the branches then fold on the
                // constant ones.  A budget bounds a recursion whose
                // branches never fold.
                static int budget = 0;
                if (depth == 0) budget = 0;
                if (g == f && !all_const) {
                    bool some_const = false, all_sized = true;
                    for (auto& ga : gargs) {
                        if (ga.empty()) all_sized = false;
                        else if (ga.is_fully_const() && ga.is_fully_def()) some_const = true;
                    }
                    if (!some_const || !all_sized || ++budget > 256) return -1;
                }
                depth++;
                int gw = vhdl_unconstrained_return_width(g, gargs, fc);
                depth--;
                return gw;
            }
            if (auto op = dynamic_cast<const UHDM::operation*>(e)) {
                if (!op->Operands() || op->Operands()->empty()) return -1;
                switch (op->VpiOpType()) {
                    case vpiNotOp: case vpiBitNegOp:
                        return ew((*op->Operands())[0]);
                    // A conversion to an unconstrained type keeps the
                    // operand's width (`return unsigned(v);`).  A QUALIFIED
                    // aggregate (`integer_vector'(0 => init)`) is as many
                    // elements as it has choices (#2279: `return init &
                    // integer_vector'(0 => init)` lost its right operand).
                    case vpiCastOp: {
                        auto agg = dynamic_cast<const UHDM::operation*>((*op->Operands())[0]);
                        auto qat = op->Typespec() ? dynamic_cast<const UHDM::array_typespec*>(
                                                        op->Typespec()->Actual_typespec())
                                                  : nullptr;
                        if (agg && agg->VpiOpType() == vpiAssignmentPatternOp && agg->Operands() && qat &&
                            qat->Elem_typespec() && qat->Elem_typespec()->Actual_typespec()) {
                            int n = 0;
                            for (auto o : *agg->Operands()) {
                                auto tp = dynamic_cast<const UHDM::tagged_pattern*>(o);
                                if (tp && tp->Typespec() && tp->Typespec()->VpiName() == "default") return -1;
                                n++;
                            }
                            int w = get_width_from_typespec(qat->Elem_typespec()->Actual_typespec(), current_instance);
                            return n > 0 && w > 0 ? n * w : -1;
                        }
                        return ew((*op->Operands())[0]);
                    }
                    // numeric_std's "+" / "-" return the longer operand's
                    // length, as the bitwise operators do (#2108).
                    case vpiAddOp: case vpiSubOp:
                    case vpiBitAndOp: case vpiBitOrOp: case vpiBitXorOp: case vpiBitXnorOp: {
                        int m = -1;
                        for (auto o : *op->Operands()) m = std::max(m, ew(o));
                        return m;
                    }
                    // A conditional expression (VHDL-2019 `return a when c
                    // else b;`): its arms' width (#2108).
                    case vpiConditionOp: {
                        if (op->Operands()->size() != 3) return -1;
                        // A condition over the constant formals picks its
                        // arm: the one a recursion ends in (`return
                        // t'(0 => init) when size = 1 else init & f(size - 1,
                        // init)`, #2333) has a width of its own.
                        RTLIL::SigSpec cv;
                        if (fold_const((*op->Operands())[0], cv))
                            return ew((*op->Operands())[cv.as_bool() ? 1 : 2]);
                        return std::max(ew((*op->Operands())[1]), ew((*op->Operands())[2]));
                    }
                    // A positional or keyed aggregate of the return type
                    // (`return (0 => init);`, the base case of #2330's
                    // recursion): one element per choice; `others` has no
                    // length of its own.
                    case vpiAssignmentPatternOp: {
                        int n = 0;
                        for (auto o : *op->Operands()) {
                            auto tp = dynamic_cast<const UHDM::tagged_pattern*>(o);
                            if (tp && tp->Typespec() && tp->Typespec()->Actual_typespec() &&
                                tp->Typespec()->Actual_typespec()->VpiName() == "default")
                                return -1;
                            n++;
                        }
                        int elw = 1;
                        if (ret_unc_array) {
                            elw = (ret_arr->Elem_typespec() && ret_arr->Elem_typespec()->Actual_typespec())
                                      ? get_width_from_typespec(ret_arr->Elem_typespec()->Actual_typespec(), current_instance)
                                      : -1;
                        }
                        return n > 0 && elw > 0 ? n * elw : -1;
                    }
                    case vpiConcatOp: {
                        // An array of composite elements: a SCALAR operand
                        // (`& c`, c an integer) is one element and a
                        // positional aggregate, qualified or not, one per
                        // choice -- not their own widths (#2414).
                        int celw = 0;
                        if (ret_unc_array && ret_arr->Elem_typespec() && ret_arr->Elem_typespec()->Actual_typespec() &&
                            !dynamic_cast<const UHDM::array_typespec*>(ret_arr->Elem_typespec()->Actual_typespec()))
                            celw = get_width_from_typespec(ret_arr->Elem_typespec()->Actual_typespec(), current_instance);
                        int sum = 0;
                        for (auto o : *op->Operands()) {
                            int k = -1;
                            if (celw > 1) {
                                const UHDM::ref_typespec* ort = nullptr;
                                if (auto r = dynamic_cast<const UHDM::ref_obj*>(o); r && r->VpiType() == vpiRefObj) {
                                    if (auto io = dynamic_cast<const UHDM::io_decl*>(r->Actual_group())) ort = io->Typespec();
                                    else if (auto ex = dynamic_cast<const UHDM::expr*>(r->Actual_group())) ort = ex->Typespec();
                                }
                                const UHDM::typespec* ot = ort ? ort->Actual_typespec() : nullptr;
                                if (ot && (ot->UhdmType() == UHDM::uhdminteger_typespec || ot->UhdmType() == UHDM::uhdmint_typespec))
                                    k = celw;
                                if (auto c = dynamic_cast<const UHDM::constant*>(o);
                                    c && (c->VpiConstType() == vpiDecConst || c->VpiConstType() == vpiIntConst ||
                                          c->VpiConstType() == vpiUIntConst))
                                    k = celw;
                                auto ag = dynamic_cast<const UHDM::operation*>(o);
                                if (ag && ag->VpiOpType() == vpiCastOp && ag->Operands() && ag->Operands()->size() == 1)
                                    ag = dynamic_cast<const UHDM::operation*>((*ag->Operands())[0]);
                                if (ag && ag->VpiOpType() == vpiAssignmentPatternOp && ag->Operands() && !ag->Operands()->empty()) {
                                    bool positional = true;
                                    for (auto e : *ag->Operands())
                                        if (!e || e->UhdmType() == UHDM::uhdmtagged_pattern) positional = false;
                                    if (positional) k = (int)ag->Operands()->size() * celw;
                                }
                            }
                            if (k <= 0) k = ew(o);
                            if (k <= 0) return -1;
                            sum += k;
                        }
                        return sum;
                    }
                    default: return -1;
                }
            }
            return -1;
        };
        std::function<int(const UHDM::any*, int)> scan = [&](const UHDM::any* st, int d) -> int {
            if (!st || d > 32) return -1;
            if (auto rs = dynamic_cast<const UHDM::return_stmt*>(st)) return ew(rs->VpiCondition());
            const UHDM::VectorOfany* stmts = nullptr;
            if (auto b = dynamic_cast<const UHDM::begin*>(st)) stmts = b->Stmts();
            else if (auto nb = dynamic_cast<const UHDM::named_begin*>(st)) stmts = nb->Stmts();
            if (stmts)
                for (auto x : *stmts)
                    if (int k = scan(x, d + 1); k > 0) return k;
            // A `return` inside a branch (`if sel = '1' then return p(1);
            // else return p(0); end if;`) sizes it too: the width fell back
            // to the rangeless type's one bit.
            if (auto ie = dynamic_cast<const UHDM::if_else*>(st)) {
                RTLIL::SigSpec cv;
                if (fold_const(ie->VpiCondition(), cv))
                    return scan(cv.as_bool() ? ie->VpiStmt() : ie->VpiElseStmt(), d + 1);
                if (int k = scan(ie->VpiStmt(), d + 1); k > 0) return k;
                return scan(ie->VpiElseStmt(), d + 1);
            }
            if (auto is = dynamic_cast<const UHDM::if_stmt*>(st)) {
                RTLIL::SigSpec cv;
                if (fold_const(is->VpiCondition(), cv) && !cv.as_bool()) return -1;   // not taken
                return scan(is->VpiStmt(), d + 1);
            }
            if (auto cs = dynamic_cast<const UHDM::case_stmt*>(st)) {
                if (cs->Case_items())
                    for (auto ci : *cs->Case_items())
                        if (int k = scan(ci->Stmt(), d + 1); k > 0) return k;
            }
            return -1;
        };
        w = scan(f->Stmt(), 0);
    }
    if (w > 0) return w;
    if (f->Io_decls()) {
        size_t i = 0;
        for (auto io : *f->Io_decls()) {
            if (i >= args.size()) break;
            const UHDM::typespec* ts = io->Typespec() ? io->Typespec()->Actual_typespec() : nullptr;
            if (is_unconstrained_vector_ts(ts)) w = std::max(w, args[i].size());
            // ... and an unconstrained ARRAY formal when the function returns
            // an unconstrained array (`double (x : integer_vector) return
            // integer_vector` over a local of `x'range` / `x'subtype`, #2370):
            // measured by its type the result was ONE element and the
            // caller read zeros.
            else if (ret_unc_array)
                if (auto fat = dynamic_cast<const UHDM::array_typespec*>(ts);
                    fat && (!fat->Ranges() || fat->Ranges()->empty()))
                    w = std::max(w, args[i].size());
            i++;
        }
    }
    return w > 0 ? w : -1;
}

// Generate process for a specific function context
RTLIL::Process* UhdmImporter::generate_process_for_context(const FunctionCallContext& ctx) {
    uhdm_trace("UHDM: Generating process for function %s (instance: %s)\n", 
        ctx.function_name.c_str(), ctx.instance_id.c_str());
    
    // Note: The context is already on the stack from process_function_with_context
    // No need to manage current_function_context as it's now tracked by the stack
    
    // Create a result wire for this context
    std::string result_wire_name = stringf("$%s_result", ctx.instance_id.c_str());
    int width = 32; // Default
    
    if (ctx.func_def && ctx.func_def->Return()) {
        width = get_width(ctx.func_def->Return(), current_instance);
    }
    if (int uw = vhdl_unconstrained_return_width(ctx.func_def, ctx.arguments, ctx.call_site); uw > 0)
        width = uw;
    
    RTLIL::Wire* result_wire = module->addWire(RTLIL::escape_id(result_wire_name), width);
    
    // Cast away const for compatibility with existing function
    FunctionCallContext& mutable_ctx = const_cast<FunctionCallContext&>(ctx);
    mutable_ctx.result_wire = result_wire;
    
    // Call the existing function with the context's information
    RTLIL::Process* proc = generate_function_process(ctx.func_def, ctx.function_name, 
                                    ctx.arguments, result_wire, ctx.call_site);
    
    return proc;
}

// Default argument values (LRM 13.5.3): `function int g(int p, int q = 3)`
// called as `g(4)`.  Every call site in the reader binds Tf_call_args()
// positionally against Io_decls(), so a call that OMITS trailing arguments
// left those formals unbound: the inlined body read nothing (`y = g(i)` had no
// driver) and the compile-time fold returned 0 (`localparam G = g(1)`).
// Before import, append each omitted trailing argument's default expression
// (the io_decl's vpiExpr) to the call's argument list, once, for every call in
// the design.  A call that omits an argument with no default is left alone.
void UhdmImporter::fill_default_call_args() {
    if (!uhdm_design || !uhdm_design->GetSerializer()) return;
    Serializer* s = uhdm_design->GetSerializer();
    int filled = 0;
    auto fill = [&](UHDM::tf_call* call, const UHDM::task_func* tf) {
        if (!call || !tf || !tf->Io_decls()) return;
        const auto& ios = *tf->Io_decls();
        size_t n = call->Tf_call_args() ? call->Tf_call_args()->size() : 0;
        if (n >= ios.size()) return;
        for (size_t k = n; k < ios.size(); k++)
            if (!ios[k] || !ios[k]->Expr()) return;   // omitted, no default
        VectorOfany* args = call->Tf_call_args();
        if (!args) { args = s->MakeAnyVec(); call->Tf_call_args(args); }
        for (size_t k = n; k < ios.size(); k++)
            args->push_back(const_cast<UHDM::any*>(static_cast<const UHDM::any*>(ios[k]->Expr())));
        filled++;
    };
    s->ForEachObject(uhdmfunc_call, [&](BaseClass* o) {
        auto fc = (UHDM::func_call*)o;
        fill(fc, fc->Function());
    });
    s->ForEachObject(uhdmtask_call, [&](BaseClass* o) {
        auto tc = (UHDM::task_call*)o;
        fill(tc, tc->Task());
    });
    if (filled && mode_debug)
        log("UHDM: filled default arguments of %d call(s)\n", filled);
}


// `t.m(args)` on a VHDL protected-type variable `t` (#2044): the method's
// function with the protected body's variables bound to `t`'s state wires
// `t.<member>` (made by create_block_local_wires).  It is imported as an
// ordinary call of that function, whose inliner seeds those variables with
// their in-flight values and writes back the ones the body assigns, as for
// any impure function that writes its process's variables.
RTLIL::SigSpec UhdmImporter::import_vhdl_protected_method_call(
        const UHDM::method_func_call* mc, const std::string& obj,
        const std::map<std::string, RTLIL::SigSpec>* input_mapping) {
    std::string pobj;
    const UHDM::class_defn* cd = vhdl_protected_prefix_class(mc->Prefix(), pobj);
    if (!cd) return RTLIL::SigSpec();
    std::vector<std::string> members;
    struct Unalias {
        UhdmImporter* imp;
        std::vector<std::pair<std::string, RTLIL::Wire*>> saved;
        ~Unalias() { imp->unalias_vhdl_protected_state(saved); }
    } unalias{this, alias_vhdl_protected_state(cd, obj, mc, members)};
    auto saved_seed = vhdl_method_seed_members_;
    vhdl_method_seed_members_ = members;
    UHDM::Serializer* s = uhdm_design->GetSerializer();
    UHDM::func_call* tmp = s->MakeFunc_call();
    tmp->VpiName(mc->VpiName());
    tmp->Function(const_cast<UHDM::function*>(mc->Function()));
    tmp->VpiParent(const_cast<UHDM::any*>(mc->VpiParent()));
    tmp->VpiFile(mc->VpiFile());
    tmp->VpiLineNo(mc->VpiLineNo());
    tmp->VpiColumnNo(mc->VpiColumnNo());
    tmp->VpiEndLineNo(mc->VpiEndLineNo());
    tmp->VpiEndColumnNo(mc->VpiEndColumnNo());
    if (mc->Tf_call_args()) {
        UHDM::VectorOfany* args_vec = s->MakeAnyVec();
        for (auto a : *mc->Tf_call_args()) args_vec->push_back(a);
        tmp->Tf_call_args(args_vec);
    }
    RTLIL::SigSpec r = import_expression(tmp, input_mapping);
    vhdl_method_seed_members_ = saved_seed;
    return r;
}

std::vector<std::pair<std::string, RTLIL::Wire*>> UhdmImporter::alias_vhdl_protected_state(
        const UHDM::class_defn* cd, const std::string& obj, const UHDM::any* call, std::vector<std::string>& keys) {
    std::string scope = get_current_gen_scope();
    // The process variable's state is `<scope>.<obj>.<key>`; inside another
    // object's method, `obj` is that object's member, whose state that call
    // aliased as `obj.<key>` (the fallback below).
    std::string base = scope.empty() ? obj : scope + "." + obj;
    std::vector<std::pair<std::string, const UHDM::variables*>> state;
    vhdl_protected_state_keys(cd, "", state);
    std::vector<std::pair<std::string, RTLIL::Wire*>> saved;
    std::vector<std::pair<std::string, RTLIL::Wire*>> wires;
    for (auto& [k, mv] : state) {
        auto it = name_map.find(base + "." + k);
        if (it == name_map.end() || !it->second) it = name_map.find(obj + "." + k);
        if (it == name_map.end() || !it->second)
            log_error("%s: method '%s' of protected-type variable '%s': a shared variable of a protected "
                      "type is supported only when ONE process uses it (#2252)\n",
                      get_src_attribute(call).c_str(), std::string(call->VpiName()).c_str(), obj.c_str());
        wires.push_back({k, it->second});
    }
    std::vector<ProtCcvSaved> ccv_saved;
    for (auto& [k, w] : wires) {
        auto old = name_map.find(k);
        saved.push_back({k, old != name_map.end() ? old->second : nullptr});
        name_map[k] = w;
        keys.push_back(k);
        auto cit = current_comb_values.find(k);
        ProtCcvSaved sv;
        sv.key = k;
        if (cit != current_comb_values.end()) sv.before = cit->second;
        std::string wn = w->name.str();
        if (!wn.empty() && wn[0] == '\\') wn = wn.substr(1);
        auto wit = current_comb_values.find(wn);
        if (wit != current_comb_values.end()) {
            current_comb_values[k] = wit->second;
            sv.seeded = wit->second;
        } else {
            current_comb_values.erase(k);
        }
        ccv_saved.push_back(sv);
    }
    vhdl_prot_ccv_stack_.push_back(std::move(ccv_saved));
    return saved;
}

void UhdmImporter::unalias_vhdl_protected_state(const std::vector<std::pair<std::string, RTLIL::Wire*>>& saved) {
    if (!vhdl_prot_ccv_stack_.empty()) {
        // A value threaded under the bare name during the call is the
        // object's: keep it under the wire's name, then give the name back.
        for (auto& sv : vhdl_prot_ccv_stack_.back()) {
            const std::string& k = sv.key;
            auto nit = name_map.find(k);
            auto cit = current_comb_values.find(k);
            // Only a value WRITTEN under the bare name during the call: the
            // one seeded from the wire is older than whatever the wire's
            // own entry has become since.
            bool written = cit != current_comb_values.end() && (!sv.seeded || cit->second != *sv.seeded);
            if (written && nit != name_map.end() && nit->second &&
                cit->second.size() == nit->second->width) {
                std::string wn = nit->second->name.str();
                if (!wn.empty() && wn[0] == '\\') wn = wn.substr(1);
                current_comb_values[wn] = cit->second;
            }
            if (sv.before) current_comb_values[k] = *sv.before;
            else current_comb_values.erase(k);
        }
        vhdl_prot_ccv_stack_.pop_back();
    }
    for (auto it = saved.rbegin(); it != saved.rend(); ++it) {
        if (it->second) name_map[it->first] = it->second;
        else name_map.erase(it->first);
    }
}

YOSYS_NAMESPACE_END
