# An unconstrained formal bound to another call's result (`possum(rot(sv))`,
# #2400): the inner call returns `r : state_vec(x'range)`, so the outer
# formal takes that range -- ascending or descending -- and its `for i in
# x'range` unrolls and `x'left` reads the actual's left bound.  The loop was
# refused (#2332).  Reference: nvc co-sim over every input, and the checks
# proven in test_structural.ys.
# top: vhdl_func_nested_call_range
# mode: uhdm-only
dut.vhd
