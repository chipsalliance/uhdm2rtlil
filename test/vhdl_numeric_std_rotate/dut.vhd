-- numeric_std shifts and rotates (#2024).  SHIFT_RIGHT of a SIGNED is
-- arithmetic; a rotation is by COUNT mod length.  GHDL's synthesis makes
-- SHIFT_RIGHT of a SIGNED a LOGICAL shift (its simulator gives the
-- arithmetic one), so `srs` and `srn` are proven by value in
-- test_structural.ys rather than against ghdl_ref.v.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_numeric_std_rotate is
  port (d   : in  std_logic_vector(7 downto 0);
        n   : in  std_logic_vector(3 downto 0);
        rl3 : out std_logic_vector(7 downto 0);
        rr2 : out std_logic_vector(7 downto 0);
        rln : out std_logic_vector(7 downto 0);
        rrn : out std_logic_vector(7 downto 0);
        sl  : out std_logic_vector(7 downto 0);
        sru : out std_logic_vector(7 downto 0);
        srs : out std_logic_vector(7 downto 0);
        srn : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of vhdl_numeric_std_rotate is
  signal cnt : natural range 0 to 15;
begin
  cnt <= to_integer(unsigned(n));
  rl3 <= std_logic_vector(rotate_left(unsigned(d), 3));
  rr2 <= std_logic_vector(rotate_right(unsigned(d), 2));
  rln <= std_logic_vector(rotate_left(unsigned(d), cnt));
  rrn <= std_logic_vector(rotate_right(unsigned(d), cnt));
  sl  <= std_logic_vector(shift_left(unsigned(d), cnt));
  sru <= std_logic_vector(shift_right(unsigned(d), cnt));
  srs <= std_logic_vector(shift_right(signed(d), 3));
  srn <= std_logic_vector(shift_right(signed(d), cnt));
end architecture;
