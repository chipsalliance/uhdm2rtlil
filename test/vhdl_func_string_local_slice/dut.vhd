-- Slices of a STRING local written from nested calls in an inlined function
-- (#2435): each slice lands on its characters, the left one at the MSB end,
-- and the function's result is as long as the local's range.
entity vhdl_func_string_local_slice is
    port (sel     : in  bit;
          check_1 : out boolean;
          check_2 : out boolean;
          check_3 : out boolean;
          check_4 : out boolean);
end entity;

architecture rtl of vhdl_func_string_local_slice is
    type t is (apple, banana, cherry);
    type ta is array (t range <>) of integer;

    function encode (d : t) return string is
    begin
        return (1 => character'val(t'pos(d) + 65));
    end function;

    -- a literal range
    function enc2 (a : ta) return string is
        variable r : string(1 to 2);
    begin
        r(1 to 1) := encode(a'left);
        r(2 to 2) := encode(a'right);
        return r;
    end function;

    -- a range over the formal's length; the actual may be NULL
    function enc3 (a : ta) return string is
        variable r : string(1 to 2 + a'length);
    begin
        r := (others => '.');
        r(1 to 1) := encode(a'left);
        r(2 to 2) := encode(a'right);
        return r;
    end function;

    -- a descending range: r(4) is the leftmost character
    function enc4 (a : ta) return string is
        variable r : string(4 downto 2);
    begin
        r := (others => '-');
        r(4 downto 4) := encode(a'right);
        r(2 downto 2) := encode(a'left);
        return r;
    end function;
begin
    process (sel) is
        variable u : ta(apple to banana);
        variable n : ta(cherry downto banana);
        variable z : ta(banana downto cherry);
        variable w : ta(apple to cherry);
    begin
        check_1 <= enc2(u) = "AB";
        check_2 <= enc3(z) = "BC";
        check_3 <= enc3(w) = "AC...";
        if sel = '1' then
            check_4 <= enc4(n) = "B-C";
        else
            check_4 <= enc2(n) = "CB";
        end if;
    end process;
end architecture;
