-- A slice of an array-of-arrays CONSTANT (`a(2 to 3)` of `int_vec2(1 to
-- 3)(1 to 2)`) is refused (#2320): it was cut in the constant's folded
-- layout, and the elements of each row came out swapped (check_1 read
-- FALSE).
entity vhdl_array_of_arrays_slice_refused is
    port (check_1 : out boolean);
end entity;

architecture rtl of vhdl_array_of_arrays_slice_refused is
    type int_vec2 is array (natural range <>) of integer_vector;
    constant a : int_vec2(1 to 3)(1 to 2) := ((1, 2), (3, 4), (5, 6));
    signal w : int_vec2(1 to 2)(1 to 2);
begin
    w <= a(2 to 3);
    check_1 <= w(1)(1) = 3 and w(1)(2) = 4 and w(2)(2) = 6;
end architecture;
