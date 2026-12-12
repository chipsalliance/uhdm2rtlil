# numeric_std SHIFT_LEFT / SHIFT_RIGHT / ROTATE_LEFT / ROTATE_RIGHT, constant and variable counts, on UNSIGNED and SIGNED (#2024).
# No co-sim: GHDL's synthesis (the co-sim reference) gets SHIFT_RIGHT of a
# SIGNED and rotations by count >= length wrong; see test_structural.ys.
# top: vhdl_numeric_std_rotate
# mode: uhdm-only
# ghdl: vhdl_numeric_std_rotate dut.vhd -e vhdl_numeric_std_rotate
dut.vhd
