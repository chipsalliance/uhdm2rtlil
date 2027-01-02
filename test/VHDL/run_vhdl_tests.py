#!/usr/bin/env python3
"""Read every VHDL test of the Surelog submodule through read_uhdm.

Nothing is copied: the sources are the files of third_party/Surelog
(tests/*/ and third_party/tests/*/), found through each test's own `.sl`
command file.  A test is a VHDL test when its command line -- or, for a
`-batch` test, any line of its batch file -- names a .vhd / .vhdl source.
A batch test is one CASE per line (GhdlGna, GhdlSynth, GhdlVests, NvcRegress,
NvcUnit, ...), a plain test is one case.

Each case runs Surelog with the test's own arguments, then
`read_uhdm; proc; check` in Yosys, and lands in one of:

  pass            read_uhdm read the design
  no-top          the design is empty after the read although the case
                  declares an entity or a module (an entity whose generic has
                  no default is not an implicit top): nothing was checked.
                  Counted only, like a rejection -- never a pass
  n/a             the design is empty because there is nothing to read: the
                  case's own files declare packages only, no entity and no
                  module.  Not a pass either, counted in its own column
  surelog-reject  Surelog reported an error or wrote no database: the case
                  never reaches the reader (testbenches, constructs Surelog
                  does not lower yet)
  expected-reject a surelog-reject of a case listed in expected_reject.txt:
                  a negative test, one meant to fail analysis or elaboration
  read-fail       read_uhdm / proc / check stopped with an ERROR
  expected-refusal a read-fail of a case listed in expected_refusal.txt, with
                  the message listed there: the reader correctly refuses
                  simulation-only code the design reaches
  read-crash      Yosys died on a signal
  timeout         either tool ran out of time -- or, under --mem-limit-kb, of
                  memory: a few cases grow without bound, and unbounded they
                  take a 16 GB CI runner down with them

`expected_reject.txt` lists the negative tests, each with its evidence (the
upstream GHDL testsuite.sh runs analyze_failure / elab_failure on it, nvc
1.23.1 rejects it, it is a VESTS non_compliant test).  Each entry also
records Surelog's first error (`PA0207@AlertLogPkg.vhd:2862`, which a
surelog-reject reports as its detail), so that a negative label cannot hide
another bug.  It is a ratchet too: a listed case that Surelog accepts fails
the run (Surelog lost the diagnostic, or the entry is wrong), and so does
one rejected with another first error -- another code, or in another file;
another line of the same file is only reported, lines move --, and a reject
that is not listed stays a surelog-reject.  It is edited by hand -- `--update` does not touch it -- since
every entry needs its evidence.

`expected_refusal.txt` lists the cases whose read correctly stops on
simulation-only code (a time wait, `now`, a package's shared variable, a
protected type's state, an access object, a stimulus loop past the unroll
bound), each with its construct and the reader's message.  A ratchet too: a
listed case that reads clean, or that fails with another message (another
construct or another issue: compared without its file:line locations and
the names it quotes; the entry may go on with a note, such as the issue it
cites), fails the run, and a read-fail that is not
listed stays a read-fail.  A case is listed there or in expected.txt, never
in both; `--update` leaves the refusals out of expected.txt and does not
touch expected_refusal.txt.

`generics.txt` gives the Surelog arguments (`-P<name>=<value>`) a case needs
beyond its own command line: the values of a top-level generic with no
default, which the upstream suite sets on its simulator's command line.  One
case per line, its name first; a line naming no case fails the run.

`expected.txt` lists the cases that reach the reader and do NOT pass, with
their status.  It is a ratchet in both directions: a case that starts failing
and a listed case that starts passing both make the run fail, so an entry is
removed in the commit that fixes it (`--update` rewrites the file).  A
surelog-reject is not the reader's and is only counted here; it is Surelog's,
and `--surelog-issues` / `--file-surelog-issues` turn the rejections into
Surelog issues, one per VHDL construct (surelog_issues.py).

  ./run_vhdl_tests.py                    # everything
  ./run_vhdl_tests.py GhdlSynth Neorv32  # some suites
  ./run_vhdl_tests.py -k dff             # cases whose name contains "dff"

The sweep (.github/workflows/sweep-vhdl.yml) splits the run: each shard runs
`--shard K/N --json part.json`, which only records, and one last job runs
`--report part*.json --markdown summary.md`, which prints the table and
applies the ratchet to the whole set.

`--prove` adds the *Cob variants' own correctness check.  A Cob case brings
its top-level signals out as ports, and each `check_<n>` port is TRUE when the
design computes what its source says it computes.  Each Cob case that reads
clean then has every check_<n> port proven on the read_uhdm netlist
(prove_case), and `cob_expected.txt` lists the cases whose checks do not all
prove, with the checks that fail: a second ratchet, in both directions, that
`--update` rewrites with the first.  A case that reads clean only because the
reader dropped what it computes is a read pass and a proof failure.

`--values` (opt-in; the default run is unchanged) adds a value check to every
non-Cob case that reads clean: nvc on the original source against the
read_uhdm netlist (values.py: a co-simulation for a top with ports, the
netlist's assertions against nvc's clean run for a self-checking testbench).
Each such case gets a verdict -- ok, mismatch, or skip with its reason -- and
`expected_values.txt` lists the mismatches that are known, each with its
analysis (an `analyzed:` entry, such as std_logic_arith's CONV_INTEGER of a
metavalue, which must carry the flag the check reports).  A third ratchet,
both ways: a mismatch that is not listed fails the run, and so does a listed
case that is no longer a mismatch.

A timeout is a measure of the machine as much as of the reader: a case that
moves between `timeout` and another status is reported and does not fail the
run.
"""

import argparse
import concurrent.futures
import json
import os
import re
import resource
import shlex
import shutil
import signal
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
SURELOG_SRC = REPO / "third_party" / "Surelog"
SURELOG = REPO / "build" / "third_party" / "Surelog" / "bin" / "surelog"
YOSYS = REPO / "out" / "current" / "bin" / "yosys"
PLUGIN = REPO / "build" / "uhdm2rtlil.so"
EXPECTED = HERE / "expected.txt"
EXPECTED_REJECT = HERE / "expected_reject.txt"
EXPECTED_REFUSAL = HERE / "expected_refusal.txt"
COB_EXPECTED = HERE / "cob_expected.txt"
EXPECTED_VALUES = HERE / "expected_values.txt"
VALUES = None  # values.py, under --values
GENERICS = HERE / "generics.txt"
WORK = HERE / "work"

VHDL_SRC = re.compile(r"\.vhdl?\b", re.I)
SURELOG_ERR = re.compile(r"^\[(ERR|FAT|SNT):", re.M)
# The first error of a Surelog log: its code and where (`[SNT:PA0207]
# /path/AlertLogPkg.vhd:2862:7: ...`).
SURELOG_FIRST = re.compile(r"^\[(?:ERR|FAT|SNT):(\w+)\]\s+(?:(\S+?):(\d+):)?", re.M)


def first_error(log):
    """`CODE@file:line` of the first error of a Surelog log (`CODE` alone
    when it has no location), or `no-database`."""
    m = SURELOG_FIRST.search(log)
    if m is None:
        return "no-database"
    if m.group(2) is None:
        return m.group(1)
    return f"{m.group(1)}@{os.path.basename(m.group(2))}:{m.group(3)}"
READER_STATUSES = ("read-fail", "read-crash", "timeout")


def split_args(line):
    return shlex.split(line, comments=False)


def cases_of(sl):
    """The (name, cwd, args) cases of one Surelog test, [] if not VHDL."""
    suite = sl.stem
    args = split_args(sl.read_text())
    if "-batch" not in args:
        if not any(VHDL_SRC.search(a) for a in args):
            return []
        return [(suite, sl.parent, args)]
    batch = sl.parent / args[args.index("-batch") + 1]
    text = batch.read_text()
    if not VHDL_SRC.search(text):
        return []
    cases = []
    seen = {}
    for line in text.splitlines():
        a = split_args(line)
        if not a:
            continue
        cwd = sl.parent
        out = []
        label = None
        i = 0
        while i < len(a):
            if a[i] == "-cd" and i + 1 < len(a):
                cwd = sl.parent / a[i + 1]
                i += 2
            elif a[i] == "-l" and i + 1 < len(a):
                label = a[i + 1]
                i += 2
            else:
                out.append(a[i])
                i += 1
        if label is None:
            label = next((x for x in out if VHDL_SRC.search(x)), "case")
        label = re.sub(r"\.log$", "", label)
        name = f"{suite}/{cwd.relative_to(sl.parent).as_posix()}/{label}"
        n = seen.get(name, 0)
        seen[name] = n + 1
        if n:
            name = f"{name}#{n}"
        cases.append((name, cwd, out))
    return cases


def discover():
    cases = []
    for root in ("tests", "third_party/tests"):
        for sl in sorted((SURELOG_SRC / root).glob("*/*.sl")):
            if sl.stem == sl.parent.name:
                cases += cases_of(sl)
    return cases


def read_generics():
    """{case: [arg, ...]} of generics.txt: Surelog arguments (`-P<name>=<value>`)
    appended to a case's own command line.  A case whose top-level entity has
    a generic with no default is not elaborated without them; the values are
    the ones the upstream suite passes (GHDL's testsuite.sh `-g`, nvc's
    `-g`).  One line per case, shell-quoted like a .sl line."""
    gen = {}
    if GENERICS.exists():
        for line in GENERICS.read_text().splitlines():
            if line.strip().startswith("#"):
                continue
            a = split_args(line)
            if a:
                gen[a[0]] = a[1:]
    return gen


def apply_generics(cases, gen):
    """The cases with their generics.txt arguments appended.  A listed case
    that does not exist is an error, so the file cannot go stale."""
    names = {c[0] for c in cases}
    unknown = sorted(set(gen) - names)
    if unknown:
        sys.exit("generics.txt names no such case: " + ", ".join(unknown))
    return [(n, cwd, args + gen.get(n, [])) for n, cwd, args in cases]


MEM_LIMIT_KB = 0  # --mem-limit-kb: address space of each tool run, 0 = none
OUT_OF_MEMORY = re.compile(r"std::bad_alloc|[Oo]ut of memory|Cannot allocate memory")


def limit_memory():
    if MEM_LIMIT_KB:
        resource.setrlimit(resource.RLIMIT_AS, (MEM_LIMIT_KB * 1024,) * 2)


def run(cmd, cwd, timeout):
    """(returncode or None on timeout, output)."""
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, errors="replace",
                         start_new_session=True, preexec_fn=limit_memory)
    try:
        out, _ = p.communicate(timeout=timeout)
        return p.returncode, out
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return None, ""


PROOF_OK = ("proven", "no-check")


def cob_helpers():
    """Surelog's scripts/check_vhdl_cob_hand.py, for the port-range parser."""
    sys.path.insert(0, str(SURELOG_SRC / "scripts"))
    import check_vhdl_cob_hand
    return check_vhdl_cob_hand


def prove_case(name, cwd, args, out, uhdm, timeout):
    """Prove every check_<n> port of a *Cob case that read clean.

    A Cob variant brings its top-level signals out as ports, and each
    `check_<n>` port is TRUE when the design computes what the source says it
    computes.  The read_uhdm netlist (`proc; flatten; opt`, $check / $print
    deleted) must prove each one with `sat -verify` (`clk2fflogic; sat -seq 20
    -set-init-zero` when flops or memories remain), for the inputs inside
    their declared VHDL ranges -- an integer-range or enumeration `in` port is
    held in range by a wrapper, ok_<n> = !in_range or check_<n>.

    Returns "proven", "no-check" (no check port), "fails check_<n> ...",
    "vacuous ..." (the proof holds only through a combinational loop),
    "error ..." or "timeout"."""
    files = [a for a in args if a.lower().endswith((".vhd", ".vhdl"))]
    top = Path(files[-1]).name.split(".cob.")[0].lower() if files else "top"

    def yosys(script):
        rc, log = run([str(YOSYS), "-q", "-m", str(PLUGIN), "-p", script], out, timeout)
        return rc, log

    def reader(hier):
        return (f"read_uhdm {uhdm}; {hier}; proc; flatten; "
                "delete t:$check t:$print t:$assert; opt; ")

    read = reader(f"hierarchy -top {top}")
    rc, log = yosys(read + "write_json cob_top.json")
    if rc and "not found" in log:
        read = reader("hierarchy -auto-top")
        rc, log = yosys(read + "write_json cob_top.json")
    if rc is None:
        return "timeout"
    if rc:
        m = re.search(r"^ERROR: (.*)$", log, re.M)
        return "error " + (m.group(1) if m else f"exit {rc}")[:120]
    modules = json.loads((out / "cob_top.json").read_text())["modules"]
    if top not in modules:
        top = next((m for m, d in modules.items()
                    if d.get("attributes", {}).get("top")), None)
        if top is None:
            return "error no top module"
    ports = modules[top]["ports"]
    checks = sorted((p for p in ports if re.fullmatch(r"check_\d+", p)),
                    key=lambda p: int(p[6:]))
    if not checks:
        return "no-check"
    conds = []
    try:
        ch = cob_helpers()
        ranges = ch.in_ranges(ch.vhdl_text(str(cwd), files), top)
    except Exception:
        ranges = {}
    for p, b in ranges.items():
        if p not in ports or ports[p]["direction"] != "input":
            continue
        width = len(ports[p]["bits"])
        if b[0] == "enum":
            if 2 ** width > b[1]:
                conds.append(f"(\\{p}  < {width}'d{b[1]})")
        elif b[0] < 0:
            conds.append(f"($signed(\\{p} ) >= {b[0]} && $signed(\\{p} ) <= {b[1]})")
        else:
            conds.append(f"(\\{p}  >= {b[0]} && \\{p}  <= {b[1]})")
    if conds:
        decls, conns = [], []
        for p, d in ports.items():
            width = len(d["bits"])
            vec = f"[{width - 1}:0] " if width > 1 else ""
            if d["direction"] == "input":
                decls.append(f"input {vec}\\{p} ")
                conns.append(f".\\{p} (\\{p} )")
            else:
                decls.append(f"output {vec}\\cob_o_{p} ")
                conns.append(f".\\{p} (\\cob_o_{p} )")
        decls += [f"output \\ok_{c} " for c in checks]
        (out / "ok_wrap.v").write_text(
            "module cob_ok_wrap(" + ",\n  ".join(decls) + ");\n"
            + f"  \\{top}  cob_dut (" + ", ".join(conns) + ");\n"
            + "  wire cob_in_range = " + " && ".join(conds) + ";\n"
            + "".join(f"  assign \\ok_{c}  = !cob_in_range || \\cob_o_{c} ;\n"
                      for c in checks)
            + "endmodule\n")
        read = (f"read_uhdm {uhdm}; read_verilog -sv ok_wrap.v; "
                "hierarchy -top cob_ok_wrap; proc; flatten; "
                "delete t:$check t:$print t:$assert; opt; ")
        outs = {c: "ok_" + c for c in checks}
    else:
        outs = {c: c for c in checks}
    rc, log = yosys(read + "select -assert-none t:*dff* t:*dlatch* t:$mem*")
    sat = ("sat -verify" if rc == 0 else
           "clk2fflogic; sat -verify -seq 20 -set-init-zero -prove-skip 1")

    def proven(names):
        rc, log = yosys(read + sat + " " +
                        " ".join(f"-prove {outs[c]} 1" for c in names))
        if rc is None:
            raise TimeoutError
        if rc and "proof did fail" not in log:
            m = re.search(r"^ERROR: (.*)$", log, re.M)
            raise RuntimeError((m.group(1) if m else f"exit {rc}")[:120])
        return rc == 0

    try:
        if proven(checks):
            # A proof that holds only through a combinational loop proves
            # nothing: `check` names the loop.
            rc, log = yosys(read + "check")
            if "logic loop" in log:
                return "vacuous combinational loop"
            return "proven"
        return "fails " + " ".join(c for c in checks if not proven([c]))
    except TimeoutError:
        return "timeout"
    except RuntimeError as e:
        return f"error {e}"


VHDL_COMMENT = re.compile(r"--[^\n]*")
SV_COMMENT = re.compile(r"//[^\n]*|/\*.*?\*/", re.S)
DESIGN_UNIT = re.compile(r"^\s*(?:entity\s+\w+\s+is\b|(?:macro)?module\b)", re.I | re.M)


def declares_design(cwd, args):
    """True if a source file of the case's own command line declares an
    entity or a module -- False for a case of packages only."""
    for a in args:
        if a.startswith("-") or not re.search(r"\.(vhdl?|s?v|svh?)$", a, re.I):
            continue
        try:
            text = (cwd / a).read_text(errors="replace")
        except OSError:
            return True  # unknown: do not claim there is nothing to read
        strip = VHDL_COMMENT if VHDL_SRC.search(a) else SV_COMMENT
        if DESIGN_UNIT.search(strip.sub("", text)):
            return True
    return False


def one_case(case, timeout, keep, prove=False, values=False):
    """(name, status, detail[, proof][, {"values": [verdict, class, detail]}]):
    the proof only under --prove, for a *Cob case that read clean; the value
    verdict only under --values, for any other case that read clean."""
    name, cwd, args = case
    out = WORK / re.sub(r"[^A-Za-z0-9_.\-/#]", "_", name)
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    try:
        # -nocache: nothing is written beside the sources of the submodule.
        # -filterprotected: honour `-- synthesis translate_off` / `_on` (and
        # the pragma / synopsys / rtl_synthesis spellings), as the workflow
        # script does -- a synthesis read must not see simulation-only code.
        cmd = [str(SURELOG)] + args + ["-nocache", "-filterprotected", "-o", str(out)]
        # -synth, as read_sv passes it (SURELOG_SYNTH_FLAG= turns it off); a
        # .sl that already asks for it is left alone.
        for f in os.environ.get("SURELOG_SYNTH_FLAG", "-synth").split():
            if f not in cmd:
                cmd.append(f)
        rc, log = run(cmd, cwd, timeout)
        (out / "surelog.log").write_text(log)
        if rc is None:
            return name, "timeout", "surelog"
        if rc != 0 and MEM_LIMIT_KB and OUT_OF_MEMORY.search(log):
            return name, "timeout", "surelog: memory limit"
        uhdm = out / "slpp_all" / "surelog.uhdm"
        if SURELOG_ERR.search(log) or not uhdm.exists():
            return name, "surelog-reject", first_error(log)
        mods = out / "modules.txt"
        mods.unlink(missing_ok=True)
        script = f"read_uhdm {uhdm}; proc; check; tee -q -o {mods} ls"
        rc, log = run([str(YOSYS), "-q", "-m", str(PLUGIN), "-p", script],
                      out, timeout)
        (out / "yosys.log").write_text(log)
        if rc is None:
            return name, "timeout", "yosys"
        if rc != 0 and MEM_LIMIT_KB and OUT_OF_MEMORY.search(log):
            return name, "timeout", "yosys: memory limit"
        if rc == 0:
            # `ls` prints nothing at all for an empty design.
            if not (mods.exists() and "modules:" in mods.read_text()):
                return name, ("no-top" if declares_design(cwd, args) else "n/a"), ""
            if prove and name.split("/")[0].endswith("Cob"):
                return name, "pass", "", prove_case(name, cwd, args, out, uhdm, timeout)
            if values and not name.split("/")[0].endswith("Cob"):
                try:
                    v = list(VALUES.check(name, cwd, args, out, uhdm, str(YOSYS), str(PLUGIN)))
                finally:
                    shutil.rmtree(out / "values", ignore_errors=True)
                return name, "pass", "", {"values": v}
            return name, "pass", ""
        if rc < 0:
            return name, "read-crash", signal.Signals(-rc).name
        m = re.search(r"^ERROR: (.*)$", log, re.M)
        return name, "read-fail", (m.group(1) if m else f"exit {rc}")[:160]
    finally:
        if not keep:
            shutil.rmtree(out / "slpp_all", ignore_errors=True)


def read_expected():
    exp = {}
    if EXPECTED.exists():
        for line in EXPECTED.read_text().splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 2)
            exp[parts[0]] = parts[1]
    return exp


def write_expected(results, ran_all, old):
    exp = {} if ran_all else dict(old)
    reasons = {}
    refusals = read_expected_refusal()
    for name, status, why in results:
        exp.pop(name, None)
        if status in READER_STATUSES and name not in refusals:
            exp[name] = status
            reasons[name] = why
    with EXPECTED.open("w") as f:
        f.write("# VHDL cases of the Surelog submodule that reach read_uhdm and do not\n"
                "# pass.  A ratchet: run_vhdl_tests.py fails on a case missing here\n"
                "# that fails, and on a case listed here that passes.\n"
                "# <case> <status> [first error]\n")
        for name in sorted(exp):
            why = norm_auto(reasons.get(name, ""))
            f.write(f"{name} {exp[name]}{' ' + why if why else ''}\n")


# New statuses go at the end: the table's columns keep their places.
STATUSES = (("pass", "no-top", "surelog-reject") + READER_STATUSES +
            ("expected-reject", "n/a", "expected-refusal"))


def read_expected_reject():
    """{case: (first error, evidence)} of expected_reject.txt."""
    exp = {}
    if EXPECTED_REJECT.exists():
        for line in EXPECTED_REJECT.read_text().splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                name, first, why = (line.split(None, 2) + ["", ""])[:3]
                exp[name] = (first, why)
    return exp


def split_first_error(first):
    """(code, file, line) of a first_error() field."""
    code, _, where = first.partition("@")
    file, _, line = where.rpartition(":")
    return code, file, line


def mark_expected_rejects(rows, listed):
    """A surelog-reject of a listed case becomes an expected-reject; the rest
    of the row is kept as it is."""
    return [(r[0], "expected-reject") + tuple(r[2:])
            if r[1] == "surelog-reject" and r[0] in listed else tuple(r)
            for r in rows]


def reject_ratchet(results, listed, ran_all):
    """(listed cases Surelog accepted, listed cases it rejects with another
    first error -- another code, or in another file --, listed cases that
    timed out, listed cases that no longer exist, listed cases whose first
    error moved to another line of its file)."""
    accepted, other, timing, seen, moved = [], [], [], set(), []
    for name, status, why in results:
        seen.add(name)
        if name not in listed:
            continue
        line = f"{name}: {status} {why}".rstrip()
        if status == "expected-reject":
            want = listed[name][0]
            if why == want:
                continue
            got_code, got_file, _ = split_first_error(why)
            want_code, want_file, _ = split_first_error(want)
            if (got_code, got_file) == (want_code, want_file):
                moved.append(f"{line} (listed: {want})")
            else:
                other.append(f"{line} (listed: {want})")
        else:
            (timing if status == "timeout" else accepted).append(line)
    stale = sorted(set(listed) - seen) if ran_all else []
    return accepted, other, timing, stale, moved


def read_expected_refusal():
    """{case: (construct, first error)} of expected_refusal.txt."""
    exp = {}
    if EXPECTED_REFUSAL.exists():
        for line in EXPECTED_REFUSAL.read_text().splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                name, construct, why = (line.split(None, 2) + ["", ""])[:3]
                exp[name] = (construct, why)
    return exp


QUOTED = re.compile(r"'[^'\s]*'")
# A Yosys auto name carries the line of the C++ source that made it
# (`$auto$process.cpp:495:build_check_cell$2`), which moves with every edit
# of that file: the ratchets compare error texts with the line as N.
AUTO_ID = re.compile(r"\$auto\$([\w.+-]+):\d+")


def norm_auto(text):
    """`text` with the C++ line of every `$auto$<file>:<line>` as N."""
    return AUTO_ID.sub(r"$auto$\1:N", text)

LOCATION = re.compile(r"[\w./+-]+:\d+(?:\.\d+)?(?:-\d+(?:\.\d+)?)?:?")


def same_refusal(got, want):
    """The reader's message is the listed one -- the same construct, the
    same issue -- file:line locations and the names it quotes aside (the
    first of several refusals of one construct is not always the same).
    The listed one may go on with a note -- the issue it cites, say -- as
    expected.txt's entries do."""
    norm = lambda m: " ".join(QUOTED.sub("'_'", LOCATION.sub("", norm_auto(m))).split())
    got = norm(got)
    return bool(got) and norm(want).startswith(got)


def mark_expected_refusals(rows, listed):
    """A read-fail of a listed case with the listed message becomes an
    expected-refusal, and so does a no-top case listed as NO-TOP (a design
    with no top Surelog can elaborate: an entity with no architecture, a
    top generic with no default, ...); the rest of the row is kept as it
    is."""
    def refused(r):
        if r[0] not in listed:
            return False
        if r[1] == "no-top":
            return listed[r[0]][0] == "NO-TOP"
        return r[1] == "read-fail" and same_refusal(r[2], listed[r[0]][1])
    return [(r[0], "expected-refusal") + tuple(r[2:]) if refused(r) else tuple(r)
            for r in rows]


def refusal_ratchet(results, listed, ran_all):
    """(listed cases that read clean, listed cases that fail with another
    message, listed cases that timed out, listed cases that no longer
    exist)."""
    clean, other, timing, seen = [], [], [], set()
    for name, status, why in results:
        seen.add(name)
        if name not in listed or status == "expected-refusal":
            continue
        line = f"{name}: {status} {why}".rstrip()
        if status == "timeout":
            timing.append(line)
        elif status in READER_STATUSES:
            other.append(f"{line} (listed: {listed[name][1]})")
        else:
            clean.append(line)
    stale = sorted(set(listed) - seen) if ran_all else []
    return clean, other, timing, stale


def tally(results):
    """Per-suite and total counts of each status."""
    suites = {}
    for name, status, _ in results:
        suites.setdefault(name.split("/")[0], dict.fromkeys(STATUSES, 0))[status] += 1
    total = dict.fromkeys(STATUSES, 0)
    for counts in suites.values():
        for k in STATUSES:
            total[k] += counts[k]
    return suites, total


def print_table(results):
    suites, total = tally(results)
    width = max(len(s) for s in suites) + 2
    print(f"{'suite':<{width}}" + "".join(f"{s:>{max(16, len(s) + 1)}}" for s in STATUSES))
    for s in sorted(suites):
        print(f"{s:<{width}}" + "".join(f"{suites[s][k]:>16}" for k in STATUSES))
    print(f"{'total':<{width}}" + "".join(f"{total[k]:>16}" for k in STATUSES),
          flush=True)


def ratchet(results, expected, ran_all):
    """(new failures, unexpected successes, timing changes, stale entries)."""
    new_fail, fixed, timing = [], [], []
    seen = set()
    for name, status, why in results:
        seen.add(name)
        want = expected.get(name)
        got = status if status in READER_STATUSES else None
        if got == want:
            continue
        line = f"{name}: {status} {why}".rstrip()
        if "timeout" in (got, want):
            timing.append(f"{line} (listed as {want or 'passing'})")
        elif got:
            new_fail.append(line)
        else:
            fixed.append(f"{line} (listed as {want})")
    # A listed case that no longer exists (a Surelog bump renamed or dropped it).
    stale = sorted(set(expected) - seen) if ran_all else []
    return new_fail, fixed, timing, stale


def markdown(results, verdict, path, cob=None, proofs=None, rejects=None,
             refusals=None):
    suites, total = tally(results)
    new_fail, fixed, timing, stale = verdict

    def row(label, c):
        return (f"| {label} | {sum(c.values())} | {c['pass']} | {c['n/a']} | "
                f"{c['expected-reject']} | {c['expected-refusal']} | {c['no-top']} | "
                f"{c['surelog-reject']} | {c['read-fail']} | {c['read-crash']} | "
                f"{c['timeout']} |")

    out = ["## VHDL sweep: Surelog's VHDL tests through read_uhdm", "",
           "| suite | cases | read clean | n/a (packages only) | negative test, rejected | "
           "simulation-only, refused | no top | rejected by Surelog | reader fail | "
           "reader crash | timeout |",
           "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    out += [row(s, suites[s]) for s in sorted(suites)]
    out += [row("**total**", total), ""]
    ok = not (new_fail or fixed or stale)
    out.append("✅ `test/VHDL/expected.txt` matches this run." if ok else
               "❌ `test/VHDL/expected.txt` does not match this run.")
    for title, items in (("New reader failures", new_fail),
                         ("Unexpected successes (remove from expected.txt)", fixed),
                         ("Listed cases that no longer exist", stale),
                         ("Timing changes (not a failure)", timing)):
        if items:
            out += ["", f"<details><summary>{title}: {len(items)}</summary>", "",
                    "```"] + items[:500] + ["```", "</details>"]
    if rejects is not None:
        accepted, r_other, r_timing, r_stale, r_moved = rejects
        out.append("")
        out.append("✅ `test/VHDL/expected_reject.txt` matches this run."
                   if not (accepted or r_other or r_stale) else
                   "❌ `test/VHDL/expected_reject.txt` does not match this run.")
        for title, items in (("Listed negative tests that Surelog accepts", accepted),
                             ("Listed negative tests rejected for another reason",
                              r_other),
                             ("Listed negative tests that no longer exist", r_stale),
                             ("Listed negative tests that timed out (not a failure)", r_timing),
                             ("Listed negative tests whose first error moved to "
                              "another line (not a failure)", r_moved)):
            if items:
                out += ["", f"<details><summary>{title}: {len(items)}</summary>", "",
                        "```"] + items[:500] + ["```", "</details>"]
    if refusals is not None:
        clean, other, f_timing, f_stale = refusals
        out.append("")
        out.append("✅ `test/VHDL/expected_refusal.txt` matches this run."
                   if not (clean or other or f_stale) else
                   "❌ `test/VHDL/expected_refusal.txt` does not match this run.")
        for title, items in (("Listed refusals that read clean (remove them)", clean),
                             ("Listed refusals that fail with another message", other),
                             ("Listed refusals that no longer exist", f_stale),
                             ("Listed refusals that timed out (not a failure)", f_timing)):
            if items:
                out += ["", f"<details><summary>{title}: {len(items)}</summary>", "",
                        "```"] + items[:500] + ["```", "</details>"]
    if cob is not None:
        proofs = proofs or {}
        n = len(proofs)
        proven = sum(1 for p in proofs.values() if p == "proven")
        nocheck = sum(1 for p in proofs.values() if p == "no-check")
        out += ["", "### Cob proofs: the `check_<n>` ports of each *Cob case that reads clean", "",
                "| read clean | proven | no check port | not proven |",
                "|---:|---:|---:|---:|",
                f"| {n} | {proven} | {nocheck} | {n - proven - nocheck} |", ""]
        c_new, c_fixed, c_timing, c_stale = cob
        out.append("✅ `test/VHDL/cob_expected.txt` matches this run."
                   if not (c_new or c_fixed or c_stale) else
                   "❌ `test/VHDL/cob_expected.txt` does not match this run.")
        for title, items in (("New proof failures", c_new),
                             ("Unexpected proofs (remove from cob_expected.txt)", c_fixed),
                             ("Listed cases that were not proven", c_stale),
                             ("Proof timing changes (not a failure)", c_timing)):
            if items:
                out += ["", f"<details><summary>{title}: {len(items)}</summary>", "",
                        "```"] + items[:500] + ["```", "</details>"]
    Path(path).write_text("\n".join(out) + "\n")


def read_cob_expected():
    exp = {}
    if COB_EXPECTED.exists():
        for line in COB_EXPECTED.read_text().splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                name, _, proof = line.partition(" ")
                exp[name] = norm_auto(proof.strip())
    return exp


def write_cob_expected(proofs, ran_all, old):
    exp = {} if ran_all else {n: p for n, p in old.items() if n not in proofs}
    exp.update({n: norm_auto(p) for n, p in proofs.items() if p not in PROOF_OK})
    with COB_EXPECTED.open("w") as f:
        f.write("# *Cob cases that read clean but whose check_<n> ports read_uhdm's\n"
                "# netlist does not prove (run_vhdl_tests.py --prove).  A ratchet in\n"
                "# both directions, like expected.txt.\n"
                "# <case> <fails check_<n> ... | vacuous ... | error ...>\n")
        for name in sorted(exp):
            f.write(f"{name} {exp[name]}\n")


def cob_ratchet(proofs, expected, ran_all):
    """(new failures, unexpected successes, timing changes, stale entries) of
    the proofs.  A listed case that did not read clean this run is the reader
    ratchet's business and is not reported here."""
    new_fail, fixed, timing = [], [], []
    for name, proof in sorted(proofs.items()):
        want = expected.get(name)
        got = None if proof in PROOF_OK else norm_auto(proof)
        if got == want:
            continue
        line = f"{name}: {proof}"
        if "timeout" in (got, want):
            timing.append(f"{line} (listed as {want or 'proven'})")
        elif got:
            new_fail.append(line + (f" (listed as {want})" if want else ""))
        else:
            fixed.append(f"{line} (listed as {want})")
    stale = sorted(set(expected) - set(proofs)) if ran_all else []
    return new_fail, fixed, timing, stale


def split_proofs(rows):
    """3-tuples for the reader ratchet, {case: proof} for the Cob one."""
    return ([tuple(r[:3]) for r in rows],
            {r[0]: r[3] for r in rows if len(r) > 3 and not isinstance(r[3], dict)})


def split_values(rows):
    """{case: [verdict, class, detail]} of the --values checks."""
    return {r[0]: x["values"] for r in rows for x in r[3:]
            if isinstance(x, dict) and "values" in x}


def read_expected_values():
    """{case: note} of expected_values.txt: `<case> <note...>`, # comments."""
    exp = {}
    if EXPECTED_VALUES.exists():
        for line in EXPECTED_VALUES.read_text().splitlines():
            line = line.split("#", 1)[0].strip()
            if line:
                name, _, note = line.partition(" ")
                exp[name] = note.strip()
    return exp


def values_ratchet(values, expected, ran_all):
    """(new mismatches, listed cases no longer mismatching, analyzed entries
    whose flag is missing, listed cases absent)."""
    new, gone, unflagged, stale = [], [], [], []
    for name, (verdict, cls, detail) in sorted(values.items()):
        if verdict == "mismatch":
            if name not in expected:
                new.append(f"{name}: {cls}: {detail}")
            elif "conv_integer-metavalue" in expected[name] and "[conv_integer-metavalue]" not in detail:
                unflagged.append(f"{name}: listed as a CONV_INTEGER metavalue, but: {detail}")
        elif name in expected:
            gone.append(f"{name}: {verdict}: {detail}")
    if ran_all:
        stale = [n for n in sorted(expected) if n not in values]
    return new, gone, unflagged, stale


def finish(results, opt, ran_all, proofs=None, values=None):
    """Table (unless already printed), ratchet, exit status."""
    results.sort()
    if opt.report:
        print_table(results)
    expected = read_expected()
    if opt.update:
        write_expected(results, ran_all, expected)
        print(f"\nwrote {EXPECTED.relative_to(REPO)}")
        if opt.prove:
            write_cob_expected(proofs or {}, ran_all, read_cob_expected())
            print(f"wrote {COB_EXPECTED.relative_to(REPO)}")
        return 0
    cob = None
    if opt.prove:
        cob_exp = read_cob_expected()
        cob = cob_ratchet(proofs or {}, cob_exp, ran_all and bool(proofs))
    verdict = ratchet(results, expected, ran_all)
    new_fail, fixed, timing, stale = verdict
    rejects = reject_ratchet(results, read_expected_reject(), ran_all)
    accepted, r_other, r_timing, r_stale, r_moved = rejects
    refusals = refusal_ratchet(results, read_expected_refusal(), ran_all)
    f_clean, f_other, f_timing, f_stale = refusals
    if opt.markdown:
        markdown(results, verdict, opt.markdown, cob, proofs, rejects, refusals)
    for title, items in (("NEW FAILURES", new_fail),
                         ("UNEXPECTED SUCCESSES -- remove them from expected.txt",
                          fixed),
                         ("LISTED CASES THAT NO LONGER EXIST", stale),
                         ("TIMING CHANGES (not a failure)", timing)):
        if items:
            print(f"\n{title} ({len(items)}):\n" + "\n".join("  " + i for i in items))
    for title, items in (("LISTED NEGATIVE TESTS THAT SURELOG ACCEPTS -- remove them "
                          "from expected_reject.txt", accepted),
                         ("LISTED NEGATIVE TESTS REJECTED FOR ANOTHER REASON "
                          "(another first error code, or in another file)", r_other),
                         ("LISTED NEGATIVE TESTS THAT NO LONGER EXIST", r_stale),
                         ("NEGATIVE TEST TIMING CHANGES (not a failure)", r_timing),
                         ("NEGATIVE TEST FIRST ERRORS ON ANOTHER LINE (not a failure)",
                          r_moved)):
        if items:
            print(f"\n{title} ({len(items)}):\n" + "\n".join("  " + i for i in items))
    for title, items in (("LISTED REFUSALS THAT READ CLEAN -- remove them from "
                          "expected_refusal.txt", f_clean),
                         ("LISTED REFUSALS THAT FAIL WITH ANOTHER MESSAGE", f_other),
                         ("LISTED REFUSALS THAT NO LONGER EXIST", f_stale),
                         ("REFUSAL TIMING CHANGES (not a failure)", f_timing)):
        if items:
            print(f"\n{title} ({len(items)}):\n" + "\n".join("  " + i for i in items))
    bad = bool(new_fail or fixed or stale or accepted or r_other or r_stale
               or f_clean or f_other or f_stale)
    if cob:
        c_new, c_fixed, c_timing, c_stale = cob
        n = len(proofs or {})
        proven = sum(1 for p in (proofs or {}).values() if p == "proven")
        nocheck = sum(1 for p in (proofs or {}).values() if p == "no-check")
        print(f"\nCob proofs: {n} cases read clean, {proven} proven, "
              f"{nocheck} with no check port, {n - proven - nocheck} not proven")
        for title, items in (("NEW PROOF FAILURES", c_new),
                             ("UNEXPECTED PROOFS -- remove them from cob_expected.txt",
                              c_fixed),
                             ("LISTED COB CASES THAT WERE NOT PROVEN", c_stale),
                             ("PROOF TIMING CHANGES (not a failure)", c_timing)):
            if items:
                print(f"\n{title} ({len(items)}):\n" + "\n".join("  " + i for i in items))
        bad = bad or bool(c_new or c_fixed or c_stale)
    if opt.values:
        vals = values or {}
        by = {}
        for verdict, cls, _ in vals.values():
            by[(verdict, cls)] = by.get((verdict, cls), 0) + 1
        print(f"\nValue checks: {len(vals)} cases, " +
              ", ".join(f"{k[0]} {k[1]} {n}" for k, n in sorted(by.items())))
        v_new, v_gone, v_unflagged, v_stale = values_ratchet(vals, read_expected_values(), ran_all)
        for title, items in (("NEW VALUE MISMATCHES", v_new),
                             ("LISTED VALUE MISMATCHES THAT NO LONGER MISMATCH -- remove them "
                              "from expected_values.txt", v_gone),
                             ("ANALYZED VALUE MISMATCHES WITHOUT THEIR FLAG", v_unflagged),
                             ("LISTED VALUE CASES THAT WERE NOT CHECKED", v_stale)):
            if items:
                print(f"\n{title} ({len(items)}):\n" + "\n".join("  " + i for i in items))
        bad = bad or bool(v_new or v_gone or v_unflagged or v_stale)
    if not bad:
        print("\nas expected")
        return 0
    return 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("suites", nargs="*", help="Surelog test names (default: all)")
    ap.add_argument("-k", dest="match", help="only cases whose name contains this (@FILE: the names listed in FILE)")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--timeout", type=int, default=300, help="seconds per tool run")
    ap.add_argument("--mem-limit-kb", type=int, default=0,
                    help="address-space limit of each tool run (KB); a run that "
                         "hits it counts as a timeout")
    ap.add_argument("--update", action="store_true", help="rewrite expected.txt")
    ap.add_argument("--keep", action="store_true", help="keep each case's database")
    ap.add_argument("--list", action="store_true", help="list the cases and stop")
    ap.add_argument("--surelog-issues", action="store_true",
                    help="after the run, draft one Surelog issue per rejected "
                         "construct (see surelog_issues.py)")
    ap.add_argument("--file-surelog-issues", action="store_true",
                    help="...and open the ones not already open in Surelog")
    ap.add_argument("--shard", metavar="K/N",
                    help="run the K-th of N equal parts of the selection")
    ap.add_argument("--json", metavar="FILE",
                    help="write the results to FILE and stop: no ratchet")
    ap.add_argument("--report", nargs="+", metavar="FILE",
                    help="run nothing: table and ratchet over these --json files")
    ap.add_argument("--partial", action="store_true",
                    help="with --report: the files do not cover every case, so a "
                         "listed case that is absent is not an error")
    ap.add_argument("--markdown", metavar="FILE",
                    help="also write the table and the ratchet verdict as markdown")
    ap.add_argument("--prove", action="store_true",
                    help="also prove the check_<n> ports of every *Cob case that "
                         "reads clean, ratcheted by cob_expected.txt")
    ap.add_argument("--values", action="store_true",
                    help="also check the values of every non-Cob case that reads "
                         "clean against nvc (values.py), ratcheted by "
                         "expected_values.txt")
    opt = ap.parse_args()

    if opt.report:
        results = []
        for f in opt.report:
            results += [tuple(r) for r in json.loads(Path(f).read_text())]
        results = mark_expected_rejects(results, read_expected_reject())
        results = mark_expected_refusals(results, read_expected_refusal())
        values = split_values(results)
        results, proofs = split_proofs(results)
        return finish(results, opt, ran_all=not opt.partial, proofs=proofs, values=values)

    global MEM_LIMIT_KB, VALUES
    MEM_LIMIT_KB = opt.mem_limit_kb
    if opt.values:
        # Imported here, in the main thread: test_sim_equivalence, which the
        # co-simulation reuses, installs signal handlers when imported.
        import values as VALUES
    for tool in (SURELOG, YOSYS, PLUGIN):
        if not tool.exists():
            sys.exit(f"missing {tool}: build the project first")

    cases = apply_generics(discover(), read_generics())
    ran_all = not opt.suites and not opt.match and not opt.shard
    if opt.suites:
        known = {c[0].split("/")[0] for c in cases}
        for s in opt.suites:
            if s not in known:
                sys.exit(f"no VHDL test named {s} in the Surelog submodule")
        cases = [c for c in cases if c[0].split("/")[0] in opt.suites]
    if opt.match and opt.match.startswith("@"):
        # `-k @FILE`: exactly the case names listed in FILE, one per line.
        names = set(Path(opt.match[1:]).read_text().split())
        cases = [c for c in cases if c[0] in names]
    elif opt.match:
        cases = [c for c in cases if opt.match in c[0]]
    if opt.shard:
        k, n = (int(x) for x in opt.shard.split("/"))
        if not 1 <= k <= n:
            sys.exit(f"--shard {opt.shard}: K must be in 1..N")
        cases = cases[k - 1::n]
    if opt.list:
        print("\n".join(c[0] for c in cases))
        return 0
    if not cases:
        sys.exit("no VHDL case selected")

    results = []
    with concurrent.futures.ThreadPoolExecutor(opt.jobs) as pool:
        futs = [pool.submit(one_case, c, opt.timeout, opt.keep, opt.prove, opt.values) for c in cases]
        for i, f in enumerate(concurrent.futures.as_completed(futs), 1):
            results.append(f.result())
            if sys.stderr.isatty() and (i % 50 == 0 or i == len(futs)):
                print(f"\r{i}/{len(futs)}", end="", file=sys.stderr)
    if sys.stderr.isatty():
        print(file=sys.stderr)
    results = sorted(mark_expected_refusals(
        mark_expected_rejects(results, read_expected_reject()), read_expected_refusal()))
    if opt.json:
        Path(opt.json).write_text(json.dumps(results))
    values = split_values(results)
    results, proofs = split_proofs(results)
    if opt.json:
        print_table(results)
        return 0

    print_table(results)
    if opt.surelog_issues or opt.file_surelog_issues:
        print(flush=True)
        subprocess.run([sys.executable, str(HERE / "surelog_issues.py")] +
                       (["--file"] if opt.file_surelog_issues else []))

    return finish(results, opt, ran_all, proofs, values)


if __name__ == "__main__":
    sys.exit(main())
