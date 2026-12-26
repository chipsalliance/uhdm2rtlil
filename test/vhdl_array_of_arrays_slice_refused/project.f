# A slice of an array-of-arrays constant is refused rather than read with
# the elements of each row swapped (#2320).  Reference: nvc reads check_1
# TRUE.
# top: vhdl_array_of_arrays_slice_refused
# mode: uhdm-only
dut.vhd
