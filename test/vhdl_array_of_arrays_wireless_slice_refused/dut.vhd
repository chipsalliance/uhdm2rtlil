-- A slice of an array-of-arrays signal that nothing drives (`b(2 to 3)`,
-- `b` keeping its initial value) is refused (#2320): its array has no wire
-- and the slice read 0 (check_1 read FALSE).
entity vhdl_array_of_arrays_wireless_slice_refused is
    port (check_1 : out boolean);
end entity;

architecture rtl of vhdl_array_of_arrays_wireless_slice_refused is
    type int_vec2 is array (natural range <>) of integer_vector;
    signal b : int_vec2(1 to 3)(1 to 2) := ((1, 2), (3, 4), (5, 6));
    signal x : int_vec2(1 to 2)(1 to 2);
begin
    x <= b(2 to 3);
    check_1 <= x(1)(1) = 3 and x(2)(2) = 6;
end architecture;
