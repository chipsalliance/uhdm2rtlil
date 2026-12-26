-- Reads `v(i)(j)` of a process VARIABLE of an array of integer_vector
-- after element, row, slice and whole writes, from an initial value, on
-- ascending and descending ranges (#2320, NvcRegress array6).
entity vhdl_var_array_of_arrays_writes is
    port (si       : in  bit_vector(1 downto 0);
          sj       : in  bit;
          check_1  : out boolean;
          check_2  : out boolean;
          check_3  : out boolean;
          check_4  : out boolean;
          check_5  : out boolean;
          check_6  : out boolean;
          check_7  : out boolean;
          check_8  : out boolean;
          check_9  : out boolean;
          check_10 : out boolean);
end entity;

architecture rtl of vhdl_var_array_of_arrays_writes is
    type int_vec2 is array (natural range <>) of integer_vector;
    constant a : int_vec2(1 to 3)(1 to 2) := ((1, 2), (3, 4), (5, 6));
    constant d : int_vec2(3 downto 1)(2 downto 1) := ((1, 2), (3, 4), (5, 6));
begin
    process (si, sj) is
        variable i  : integer range 1 to 3;
        variable j  : integer range 1 to 2;
        variable v  : a'subtype;
        variable w  : int_vec2(3 downto 1)(2 downto 1);
        variable x  : int_vec2(1 to 3)(1 to 2);
        variable y  : d'subtype := d;
        variable z  : int_vec2(3 downto 1)(1 to 2);
        variable ok : boolean;
    begin
        case si is
            when "00"   => i := 1;
            when "01"   => i := 2;
            when others => i := 3;
        end case;
        if sj = '1' then j := 2; else j := 1; end if;

        -- a whole aggregate on descending ranges: w(3)(2) is its first value
        w := ((10, 20), (30, 40), (50, 60));
        check_2 <= w(i)(j) = 10 * (2 * (3 - i) + (3 - j)) and w = ((10, 20), (30, 40), (50, 60));

        -- an element write at a run-time index
        x := ((7, 8), (9, 10), (11, 12));
        x(i)(j) := 0;
        ok := true;
        for k in 1 to 3 loop
            for l in 1 to 2 loop
                if k = i and l = j then
                    ok := ok and x(k)(l) = 0;
                else
                    ok := ok and x(k)(l) = 4 + 2 * k + l;
                end if;
            end loop;
        end loop;
        check_3 <= ok;

        -- a slice write, then the slice compared with an aggregate
        x(2 to 3) := ((13, 14), (15, 16));
        check_4 <= x(2 to 3) = ((13, 14), (15, 16)) and x(3)(j) = 14 + j and
                   (x(1)(j) = 6 + j or (i = 1 and x(1)(j) = 0));

        -- a row write on a descending variable with an initial value
        y(2) := (77, 88);
        check_5 <= y = ((1, 2), (77, 88), (5, 6)) and y(2)(j) = 99 - 11 * j;

        -- `others` fills, whole and row
        x := (others => (1, 2));
        x(2) := (others => 9);
        if i = 2 then
            check_6 <= x(i)(j) = 9 and x = ((1, 2), (9, 9), (1, 2));
        else
            check_6 <= x(i)(j) = j and x = ((1, 2), (9, 9), (1, 2));
        end if;

        -- a named aggregate with `others`
        x := (2 => (5, 6), others => (3, 4));
        if i = 2 then
            check_7 <= x(i)(j) = 4 + j;
        else
            check_7 <= x(i)(j) = 2 + j;
        end if;

        -- a row write at a run-time index, by name
        x(i) := (1 => 70, 2 => 80);
        check_8 <= x(i)(j) = 60 + 10 * j and x(i) = (70, 80) and x /= ((3, 4), (5, 6), (3, 4));

        -- a row copied from another variable's row
        z := ((1, 2), (3, 4), (5, 6));
        z(j) := x(i);
        check_9 <= z(j) = (70, 80) and z(3) = (1, 2) and z(j)(2) = 80;

        -- a whole copy of a constant, then an element write
        v := a;
        ok := v = a and v(i)(j) = 2 * i - 2 + j;
        v(i)(j) := 99;
        check_10 <= ok and v /= a and v(i)(j) = 99 and v(i) /= a(i);
    end process;

    -- A process that reads no signal runs once: its variable starts at its
    -- initial value.
    once : process (all) is
        variable u  : a'subtype := a;
        variable ok : boolean;
    begin
        ok := u = a and u(3)(2) = 6;
        u(1)(2) := 99;
        u(2) := (55, 666);
        check_1 <= ok and u /= a and u(1) = (1, 99) and u(2 to 3) = ((55, 666), (5, 6)) and u(2)(2) = 666;
    end process;
end architecture;
