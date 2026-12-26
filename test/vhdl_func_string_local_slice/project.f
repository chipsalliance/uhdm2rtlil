# Slices of a STRING local of a function written from nested calls
# (`r(1 to 1) := encode(a'left)`, `r : string(1 to 2 + a'length)`, #2435):
# each lands on its characters, the left one at the MSB end, on an
# ascending and a descending local, and the result is as long as the
# local's range, also when the actual is a NULL array (its 'left, 'right
# and 'length still answer).  The slice was taken in bits and the
# function's result measured as one bit.  Reference: nvc co-sim, and the
# checks proven in test_structural.ys.
# top: vhdl_func_string_local_slice
# mode: uhdm-only
dut.vhd
