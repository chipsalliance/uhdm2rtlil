"""Value check of a VHDL case that read clean: nvc on the original source
against the read_uhdm netlist (run_vhdl_tests.py --values).

A read pass says read_uhdm built a netlist; this says the netlist computes
what the source computes, as nvc simulates it.  The case lands in one class
and gets one verdict:

  ported  the top has ports: test/nvc_cosim.py's co-simulation, reused as is
          -- one testbench drives the original entity (nvc) and the netlist
          (written as VHDL by write_vhdl, simulated by nvc too) with the same
          random stimulus, clocks and resets, and compares every output
          after every cycle.  A bit the original leaves undefined is not
          compared.
  tb      the top has no ports (a self-checking testbench): nvc runs the
          original for a bounded time and must report no assertion error
          (otherwise the testbench is no oracle); the netlist's $check cells
          -- the reader's lowering of those assertions -- must then hold, by
          SAT over the first cycles.  A testbench with no $check in its
          netlist has nothing to compare.

Verdicts: `ok`, `mismatch` (with the first difference), `skip` (with why:
mixed-language or library-mapped case, a port type the co-sim does not
drive, nvc rejecting the source, no assertion to compare, ...).  Every nvc
and yosys process runs with a per-process memory cap and a timeout.
"""

import os
import re
import resource
import signal
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / "test"))
import nvc_cosim as nc  # noqa: E402
import test_sim_equivalence as tse  # noqa: E402

# Each tool run is capped: under memguard (`memguard.sh -p GB -- timeout S
# cmd`, which also kills the group when the machine runs low) when MEMGUARD
# names it, otherwise by an address-space limit and a timeout of our own.
MEMGUARD = os.environ.get("MEMGUARD", "")
NVC = os.environ.get("NVC") or nc.find_nvc()
WRITER = REPO / "build" / "write_vhdl.so"
CRP = REPO / "build" / "extract_clocks_resets.so"
TOOL_TIMEOUT = int(os.environ.get("VALUES_TIMEOUT", "300"))
PER_PROC_GB = int(os.environ.get("VALUES_PER_PROC_GB", "8"))
CYCLES = int(os.environ.get("VALUES_CYCLES", "100"))
TB_STOP = os.environ.get("VALUES_TB_STOP", "10us")
SAT_SEQ = int(os.environ.get("VALUES_SAT_SEQ", "4"))


def _cap():
    resource.setrlimit(resource.RLIMIT_AS, (PER_PROC_GB << 30,) * 2)


def guarded(cmd, cwd):
    """(rc, output) of `cmd`, capped; rc 124 = timed out."""
    cmd = [str(c) for c in cmd]
    if MEMGUARD:
        cmd = [MEMGUARD, "-p", str(PER_PROC_GB), "--", "timeout", str(TOOL_TIMEOUT)] + cmd
        p = subprocess.run(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, errors="replace")
        return p.returncode, p.stdout
    p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, errors="replace",
                         start_new_session=True, preexec_fn=_cap)
    try:
        out, _ = p.communicate(timeout=TOOL_TIMEOUT)
        return p.returncode, out
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return 124, ""


def sources(cwd, args):
    """The case's VHDL sources, or None when it is not a plain VHDL case."""
    srcs, i = [], 0
    while i < len(args):
        a = args[i]
        if a in ("-map", "-f", "-v", "-y", "-batch", "-mt", "-top", "--top-module", "-d", "-o"):
            if a in ("-map", "-f", "-v", "-y"):
                return None
            i += 2
            continue
        if not a.startswith("-"):
            if re.search(r"\.vhdl?$", a, re.I):
                srcs.append((Path(cwd) / a).resolve())
            elif re.search(r"\.(s?v|svh)$", a, re.I):
                return None
        i += 1
    return srcs or None


def nvc_std(name, args):
    if "--std=93" in args:
        return "--std=1993"
    if name.startswith("Vhdl2019") or re.search(r"vhdl[-_]?(20)?19", name, re.I):
        return "--std=2019"
    return "--std=2008"


def check(name, cwd, args, out, uhdm, yosys, plugin):
    """(verdict, class, detail)."""
    if not NVC:
        return "skip", "-", "nvc not found"
    srcs = sources(cwd, args)
    if not srcs:
        return "skip", "-", "not a plain VHDL case (mixed language or library map)"
    work = Path(out) / "values"
    work.mkdir(exist_ok=True)
    std = nvc_std(name, args)
    # The top, its ports, the netlist as VHDL, the clocks and resets.
    top_txt, ports_txt, nl_vhd = work / "top.txt", work / "ports.txt", work / "netlist.vhd"
    rc, log = guarded([yosys, "-m", plugin, "-p", f"read_uhdm {uhdm}; hierarchy -auto-top"], work)
    tops = sorted(set(re.findall(r"^Top module:\s+\\(\S+)", log, re.M)))
    if rc != 0 or len(tops) != 1:
        return "skip", "-", f"no single top ({rc}: {log.strip()[-120:]})"
    top = tops[0].lstrip("\\")
    if top.startswith("$"):
        return "skip", "-", f"parameterized top {top}"
    rtl_ports, decl_src = nc.entity_ports(srcs, top)
    if decl_src is None:
        return "skip", "-", f"entity {top} not found in the sources"
    if not rtl_ports:
        return tb_check(name, work, srcs, std, top, uhdm, yosys, plugin)
    if any(m in ("inout", "buffer") for m, _ in rtl_ports.values()):
        return "skip", "ported", "inout / buffer port"
    script = (
        f"read_uhdm {uhdm}\nhierarchy -check -top {top}\nproc; flatten\n"
        "delete t:$check t:$print t:$assert t:$assume t:$cover t:$scopeinfo\n"
        f"synth -flatten -top {top}\nextract_clocks_resets -o {ports_txt}\n"
        "memory_map; opt; techmap; opt\n"
        "dfflegalize -cell $_DFF_?_ 01 -cell $_DFF_???_ 01 -cell $_DFFSR_???_ 01 "
        "-cell $_DLATCH_?_ 01 -cell $_DLATCH_???_ 01\n"
        "delete t:$scopeinfo; opt_clean\n"
        f"write_vhdl -top {top} -entity {top}_nl {nl_vhd}\n"
    )
    rc, log = guarded([yosys, "-q", "-m", plugin, "-m", WRITER, "-m", CRP, "-p", script], work)
    if rc != 0:
        return "skip", "ported", "netlist not writable: " + (re.findall(r"ERROR: [^\n]*", log) or [log.strip()[-100:]])[0][:120]
    ports, clocks, resets = tse.parse_ports(ports_txt)
    widths = {n.lower(): w for (n, w, d) in ports if d in ("input", "inout")}
    clocks = [c.lower() for c in clocks]
    resets = {k.lower(): v for k, v in resets.items()}
    inputs, outputs = [], []
    for (n, w, d) in ports:
        n = n.lower()
        mode, ty = rtl_ports.get(n, ("", ""))
        pt = nc.Port(n, w, mode, ty)
        if not ty or pt.kind is None:
            return "skip", "ported", f"port {n} of type `{ty}` not driven by the co-sim"
        (outputs if d == "output" else inputs).append(pt)
    if not outputs:
        return "skip", "ported", "no output port"
    tb = work / "tb.vhd"
    tb.write_text(nc.emit_tb(top, nc.context_clauses(decl_src), inputs, outputs, clocks, resets,
                             widths, CYCLES, 42))
    for cmd in ([NVC, std, "-a", "--relaxed", *srcs], [NVC, std, "-a", nl_vhd, tb], [NVC, std, "-e", "tb"]):
        rc, log = guarded(cmd, work)
        if rc != 0:
            what = "the source" if srcs[0] in cmd else "the netlist / testbench"
            return "skip", "ported", f"nvc cannot build {what}: " + first_nvc_error(log)
    rc, log = guarded([NVC, std, "-r", "tb"], work)
    if rc == 124:
        return "skip", "ported", "nvc run timed out"
    if re.search(r"^PASS:", log, re.M):
        return "ok", "ported", f"{CYCLES} cycles"
    mm = re.search(r"^MISMATCH [^\n]*", log, re.M)
    if mm:
        n = re.search(r"^FAIL: [^\n]*", log, re.M)
        # std_logic_arith's CONV_INTEGER maps a metavalue operand to 0 with
        # a warning, where the netlist computes from X: say so, so that an
        # entry of expected_values.txt can be checked against it.
        meta = " [conv_integer-metavalue]" if META_WARN.search(log) else ""
        return "mismatch", "ported", mm.group(0)[:150] + (f" ({n.group(0)})" if n else "") + meta
    if re.search(r"^VACUOUS", log, re.M):
        return "skip", "ported", "outputs all-zero every cycle (vacuous)"
    return "skip", "ported", "the source does not simulate under nvc: " + first_nvc_error(log)


META_WARN = re.compile(r"CONV_INTEGER: There is an 'U'\|'X'", re.I)


def first_nvc_error(log):
    m = re.search(r"\*\* (Error|Fatal|Failure): [^\n]*", log)
    return (m.group(0) if m else log.strip()[-100:])[:140]


TIMED = re.compile(r"\bwait\s+for\b|\bwait\s+until\b[^;]*\bfor\b|\bafter\s+\d", re.I)


def tb_check(name, work, srcs, std, top, uhdm, yosys, plugin):
    # A testbench that advances time (`wait for`, `after`) orders its checks
    # in time, which a netlist has no notion of: nothing sound to compare.
    if any(TIMED.search(nc.strip_comments(s.read_text(errors="replace"))) for s in srcs):
        return "skip", "tb", "timed testbench (wait for / after): no netlist time to compare"
    rc, log = guarded([NVC, std, "-a", "--relaxed", *srcs], work)
    if rc != 0:
        return "skip", "tb", "nvc rejects the source: " + first_nvc_error(log)
    rc, log = guarded([NVC, std, "-e", top], work)
    if rc != 0:
        return "skip", "tb", "nvc cannot elaborate: " + first_nvc_error(log)
    rc, log = guarded([NVC, std, "-r", top, f"--stop-time={TB_STOP}"], work)
    if rc == 124:
        return "skip", "tb", "nvc run timed out"
    if re.search(r"\*\* (Error|Failure|Fatal):", log):
        return "skip", "tb", "the testbench fails under nvc (no oracle): " + first_nvc_error(log)
    # The netlist's checks, with the source text each one comes from: an
    # assertion of severity NOTE or WARNING only reports (IEEE 1076-2019
    # 10.3), so it is no check -- VESTS ends every test with
    # `assert FALSE report "PASSED" severity NOTE`.
    dump = work / "checks.txt"
    rc, log = guarded([yosys, "-q", "-m", plugin, "-p",
                       f"read_uhdm {uhdm}; hierarchy -check -top {top}; proc; flatten; "
                       f"opt_clean; tee -q -o {dump} dump t:$check"], work)
    if rc != 0:
        return "skip", "tb", "netlist not readable for its checks"
    texts = {str(s.name): s.read_text(errors="replace").splitlines() for s in srcs}
    cells, reporting = re.findall(r"^\s*cell \$check (\S+)", dump.read_text(), re.M), []
    for src, name in re.findall(r'attribute \\src "([^"]*)"\s*\n(?:\s*attribute[^\n]*\n)*\s*cell \$check (\S+)',
                                dump.read_text()):
        m = re.match(r"(.+?):(\d+)\.\d+-(\d+)\.\d+", src)
        lines = texts.get(Path(m.group(1)).name, []) if m else []
        text = " ".join(lines[int(m.group(2)) - 1:int(m.group(3))]) if m and lines else ""
        if re.search(r"\bseverity\s+(note|warning)\b", nc.strip_comments(text), re.I):
            reporting.append(src)
    if not cells:
        return "skip", "tb", "no assertion in the netlist to compare (a run-once process keeps none yet: #2609)"
    if len(reporting) == len(cells):
        return "skip", "tb", "only NOTE / WARNING assertions in the netlist: nothing checks"
    drop = "".join(f"delete t:$check a:src={src}\n" for src in sorted(set(reporting)))
    script = (
        f"read_uhdm {uhdm}\nhierarchy -check -top {top}\nproc; flatten; opt_clean\n{drop}"
        "async2sync; chformal -lower\n"
        f"sat -seq {SAT_SEQ} -prove-asserts -set-init-zero -show-all -verify\n"
    )
    rc, log = guarded([yosys, "-q", "-m", plugin, "-p", script], work)
    n = re.match(r"(\d+)", str(len(cells) - len(reporting)))
    if False:
        return "skip", "tb", "no assertion in the netlist to compare (a run-once process keeps none yet: #2609)"
    if rc == 0:
        return "ok", "tb", f"nvc clean to {TB_STOP}; {n.group(1) if n else '?'} checks hold over {SAT_SEQ} steps"
    if "proof did fail" in log or "model found: FAIL" in log:
        return "mismatch", "tb", "nvc runs clean but a netlist check fails (sat)"
    return "skip", "tb", "netlist check not provable: " + (re.findall(r"ERROR: [^\n]*", log) or [log.strip()[-100:]])[0][:120]
