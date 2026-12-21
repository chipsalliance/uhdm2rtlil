-- T'image of a STATIC enumeration value (#2358): the literal's name, lower
-- case for a basic identifier, with its quotes for a character literal.
-- In a function evaluated at compile time it read 0, silently; at the top
-- level it was refused as a run-time 'image.
entity vhdl_enum_image_static is
    port ( k : in natural range 0 to 3;
           o : out natural range 0 to 3 );
end entity;
architecture test of vhdl_enum_image_static is
    type state_t is (IDLE, CHECKING, FOO, BAR);
    type ch_t is ('a', 'b');
    function img (x : state_t) return string is
    begin
        return state_t'image(x);
    end function;
    function f generic (type t; function to_string (x : t) return string is <>)
        parameter (value : t) return string is
    begin
        return to_string(value) & "s";
    end function;
    function to_string (x : state_t) return string is
    begin
        return state_t'image(x);
    end function;
    function fi is new f generic map (t => state_t);
    constant S : string := state_t'image(CHECKING);
begin
    o <= k when img(IDLE) = "idle" and to_string(FOO) & "s" = "foos" and fi(BAR) = "bars" and
                S = "checking" and state_t'image(FOO) = "foo" and ch_t'image('b') = "'b'"
         else 3 - k;
end architecture;
