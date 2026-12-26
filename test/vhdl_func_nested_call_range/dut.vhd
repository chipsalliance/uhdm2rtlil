-- An unconstrained formal whose actual is another call's result
-- (`possum(rot(sv))`, #2400): the inner call returns a local of its own
-- formal's range, and the outer body loops over `x'range` and reads
-- `x'left`, ascending and descending.
entity vhdl_func_nested_call_range is
    port (sel     : in  bit_vector(1 downto 0);
          check_1 : out boolean;
          check_2 : out boolean;
          check_3 : out boolean);
end entity;

architecture rtl of vhdl_func_nested_call_range is
    type state_vec is array (natural range <>) of integer range 0 to 7;

    function rot (x : state_vec) return state_vec is
        variable r : state_vec(x'range) := x;
    begin
        for i in x'range loop
            r(i) := (r(i) + 1) mod 8;
        end loop;
        return r;
    end function;

    function possum (x : state_vec) return integer is
        variable n : integer := 0;
    begin
        for i in x'range loop
            n := n + x(i) * (i + 1);
        end loop;
        return n;
    end function;

    function leftmost (x : state_vec) return integer is
    begin
        return x(x'left) + 10 * x'left;
    end function;

    signal s  : integer range 0 to 3;
    signal sv : state_vec(0 to 1);
    signal dv : state_vec(3 downto 2);
begin
    with sel select s <= 0 when "00", 1 when "01", 2 when "10", 3 when others;
    sv <= (s, 4);
    dv <= (s, 6);
    -- (s + 1) * 1 + 5 * 2
    check_1 <= possum(rot(sv)) = s + 11;
    -- dv(3) = s, dv(2) = 6: (s + 1) * 4 + 7 * 3
    check_2 <= possum(rot(dv)) = 4 * s + 25;
    -- x'left of rot(dv) is 3
    check_3 <= leftmost(rot(dv)) = s + 31 and leftmost(rot(sv)) = s + 1;
end architecture;
