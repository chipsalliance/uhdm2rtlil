# Reads `v(i)(j)` of a process VARIABLE of an array of integer_vector
# (`int_vec2(1 to 3)(1 to 2)`, #2320) after element, row, slice, `others`
# and whole writes, from an initial value in a run-once process, on
# ascending and descending ranges, and compares with nested aggregates.
# Such a variable was refused unless only element writes reached it; the
# lift needed a row write's in-flight value, a row `others` fill by
# element, a nested aggregate laid out as the object (lowest index at the
# LSB at both levels), and a run-once process reading only `v(..)(..)`.
# Reference: nvc co-sim over every input, and the checks proven in
# test_structural.ys.
# top: vhdl_var_array_of_arrays_writes
# mode: uhdm-only
dut.vhd
