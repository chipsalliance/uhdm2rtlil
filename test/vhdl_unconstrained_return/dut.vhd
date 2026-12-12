-- A function whose return type is UNCONSTRAINED takes the width of what it
-- returns -- here the actual's (#2013); it was imported as one bit.
library ieee;
use ieee.std_logic_1164.all;

entity vhdl_unconstrained_return is
  port (i  : in  std_logic_vector(7 downto 0);
        o4 : out std_logic_vector(3 downto 0);
        o8 : out std_logic_vector(7 downto 0);
        hi : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of vhdl_unconstrained_return is
  function invert(x : std_logic_vector) return std_logic_vector is
  begin
    return not x;
  end function;

  function swap_nibbles(x : std_logic_vector) return std_logic_vector is
  begin
    return x(x'right + 3 downto x'right) & x(x'left downto x'left - 3);
  end function;
begin
  o4 <= invert(i)(3 downto 0);
  o8 <= swap_nibbles(i);
  hi <= invert(i)(7 downto 4) xor invert(i)(3 downto 0);
end architecture;
