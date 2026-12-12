-- A function over an UNCONSTRAINED vector formal (#2023): the formal takes
-- its width and index range from the actual, `for i in v'range` unrolls
-- over it, and an initialized local reaches the return.
library ieee;
use ieee.std_logic_1164.all;

entity vhdl_unconstrained_formal is
  port (d  : in  std_logic_vector(7 downto 0);
        e  : in  std_logic_vector(0 to 3);
        p8 : out std_logic;
        p4 : out std_logic;
        r  : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of vhdl_unconstrained_formal is
  function parity(v : std_logic_vector) return std_logic is
    variable p : std_logic := '0';
  begin
    for i in v'range loop
      p := p xor v(i);
    end loop;
    return p;
  end function;

  function low_nibble_rev(v : std_logic_vector) return std_logic_vector is
    variable o : std_logic_vector(3 downto 0);
  begin
    for i in 0 to 3 loop
      o(i) := v(v'low + 3 - i);
    end loop;
    return o;
  end function;
begin
  p8 <= parity(d);
  p4 <= parity(e);
  r  <= low_nibble_rev(d) xor low_nibble_rev(e);
end architecture;
