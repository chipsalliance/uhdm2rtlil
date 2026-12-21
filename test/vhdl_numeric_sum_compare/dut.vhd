-- numeric_std `unsigned + unsigned + natural` as an operand of a relational
-- operator (#2346).  "+"(UNSIGNED, NATURAL) returns L'length bits, so the sum
-- wraps at 8 bits; inside the comparison the outer `+ 3` was a 64-bit add of
-- the zero-extended 8-bit sum and never wrapped, so the comparison with the
-- (wrapped) assigned value failed whenever a + b + 3 >= 256.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity vhdl_numeric_sum_compare is
  port ( a, b : in std_logic_vector(7 downto 0);
         y : out std_logic_vector(7 downto 0);
         z : out std_logic_vector(7 downto 0) );
end entity;
architecture rtl of vhdl_numeric_sum_compare is
  signal s : std_logic_vector(7 downto 0);
begin
  s <= std_logic_vector(unsigned(a) + unsigned(b) + 3);
  y <= s;
  z <= a when s = std_logic_vector(unsigned(a) + unsigned(b) + 3) and
               unsigned(a) - unsigned(b) - 1 = unsigned(s) - unsigned(b) - unsigned(b) - 4
       else not a;
end architecture;
