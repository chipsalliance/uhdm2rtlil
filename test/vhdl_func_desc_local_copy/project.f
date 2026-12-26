# A function local of a DESCENDING range that copies its formal, whole
# (`r := x`) or as its initial value (`variable r : t(x'range) := x`), then
# is written by element and returned into a descending target (found with
# #2400).  The whole copy landed reversed in the local's layout, and the
# initialised local was read in the formal's layout but written in its
# own, at a constant or a run-time index: check_1..4 read FALSE.
# Reference: nvc co-sim over every input, and the checks proven in
# test_structural.ys.
# top: vhdl_func_desc_local_copy
# mode: uhdm-only
dut.vhd
