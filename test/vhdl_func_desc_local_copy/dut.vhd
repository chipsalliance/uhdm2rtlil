-- A function local of a DESCENDING range that copies its formal (`r :=
-- x`, or `:= x` as its initial value), is written by element, and is
-- returned into a descending target (found with #2400).
entity vhdl_func_desc_local_copy is
    port (sel     : in  bit_vector(1 downto 0);
          check_1 : out boolean;
          check_2 : out boolean;
          check_3 : out boolean;
          check_4 : out boolean);
end entity;

architecture rtl of vhdl_func_desc_local_copy is
    type state_vec is array (natural range <>) of integer range 0 to 7;

    function asg (x : state_vec) return state_vec is
        variable r : state_vec(x'range);
    begin
        r := x;
        return r;
    end function;

    function inc_left (x : state_vec) return state_vec is
        variable r : state_vec(x'range) := x;
    begin
        r(x'left) := (r(x'left) + 1) mod 8;
        return r;
    end function;

    function rot (x : state_vec) return state_vec is
        variable r : state_vec(x'range) := x;
    begin
        for i in x'range loop
            r(i) := (r(i) + 1) mod 8;
        end loop;
        return r;
    end function;

    -- an element write at a run-time index
    function clear_at (x : state_vec; k : integer) return state_vec is
        variable r : state_vec(x'range) := x;
    begin
        r(k) := 0;
        return r;
    end function;

    signal s  : integer range 0 to 3;
    signal dv : state_vec(3 downto 2);
    signal ra : state_vec(3 downto 2);
    signal rb : state_vec(3 downto 2);
    signal rc : state_vec(3 downto 2);
    signal rd : state_vec(3 downto 2);
    constant c56 : state_vec(3 downto 2) := (5, 6);
begin
    with sel select s <= 0 when "00", 1 when "01", 2 when "10", 3 when others;
    dv <= (s, 6);
    -- r := x keeps every element at its index
    ra <= asg(dv);
    check_1 <= ra(3) = s and ra(2) = 6;
    -- only dv(3), the left element, is incremented
    rb <= inc_left(dv);
    check_2 <= rb(3) = s + 1 and rb(2) = 6;
    -- every element incremented in a loop over x'range
    rc <= rot(dv);
    check_3 <= rc(3) = s + 1 and rc(2) = 7;
    -- s odd clears dv(3), s even dv(2)
    rd <= clear_at(c56, 2 + s mod 2);
    check_4 <= (s mod 2 = 1 and rd(3) = 0 and rd(2) = 6) or (s mod 2 = 0 and rd(3) = 5 and rd(2) = 0);
end architecture;
