# String slice writes from nested calls in an inlined function (#2435): o
# reads "AB", as in nvc 1.23.1.  It was refused.
# top: vhdl_inline_string_slice
# mode: uhdm-only
dut.vhd
