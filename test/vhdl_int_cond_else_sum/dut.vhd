-- An integer sum in the ELSE arm of a conditional expression of booleans
-- (#2329): `true when m = 0 else s = a + b + 1`.  The conditional's
-- unsigned (SystemVerilog) context reached the outer `+ 1`, which
-- zero-extended the 32-bit signed `a + b`: a negative sum read
-- 2**32 + sum and the comparison was false.  k = m only when chk holds.
entity vhdl_int_cond_else_sum is
  port ( a : in integer range -20 to 20;
         b : in integer range -20 to 20;
         m : in integer range 0 to 2;
         y : out integer range -64 to 63;
         k : out integer range 0 to 3 );
end entity;
architecture rtl of vhdl_int_cond_else_sum is
  signal s : integer range -64 to 63;
  signal chk : boolean;
begin
  s <= a + b + 1;
  y <= s;
  chk <= true when m = 0 else s = a + b + 1;
  k <= m when chk else 3;
end architecture;
