-- An inlined function (its argument is a process variable) writes slices of
-- a string local from nested calls: nvc 1.23.1 reads o = "AB".  The inliner
-- selects the string in bits, so o read X; the read is refused (#2435).
entity vhdl_inline_string_slice_refused is port (o : out string(1 to 2)); end;
architecture test of vhdl_inline_string_slice_refused is
    type t is (apple, banana, cherry);
    type ta is array (t range <>) of integer;
    function encode (d : t) return string is
    begin
        return (1 => character'val(t'pos(d) + 65));
    end function;
    function encode (a : ta) return string is
        variable r : string(1 to 2);
    begin
        r(1 to 1) := encode(a'left);
        r(2 to 2) := encode(a'right);
        return r;
    end function;
begin
    p1: process (all) is
        variable n : ta(apple to banana);
    begin
        o <= encode(n);
    end process;
end;
