-- An ALIAS of an unconstrained formal (`alias av : ... is v`), and a loop
-- whose `next when` / `exit when` carry their condition on the statement
-- (GhdlSynth loop01 / loop05).  The alias read nothing, and the conditions
-- were ignored: `next when c` skipped every iteration's tail.
library ieee;
use ieee.std_logic_1164.all;

entity vhdl_alias_next_when is
  port (d : in  std_logic_vector(7 downto 0);
        e : in  std_logic_vector(0 to 3);
        m : in  std_logic_vector(7 downto 0);
        f : out integer range -1 to 7;
        g : out integer range -1 to 7;
        n : out integer range 0 to 8);
end entity;

architecture rtl of vhdl_alias_next_when is
  -- lowest set bit of v, skipping the bits set in mask
  function ffs_masked(v : std_logic_vector; mask : std_logic_vector) return integer is
    alias av : std_logic_vector(v'length - 1 downto 0) is v;
    alias am : std_logic_vector(mask'length - 1 downto 0) is mask;
  begin
    for i in av'reverse_range loop
      next when am(i) = '1';
      if av(i) = '1' then
        return i;
      end if;
    end loop;
    return -1;
  end function;

  -- number of leading ones, from the left end
  function lead_ones(v : std_logic_vector) return integer is
    alias av : std_logic_vector(0 to v'length - 1) is v;
    variable c : integer := 0;
  begin
    for i in av'range loop
      exit when av(i) = '0';
      c := c + 1;
    end loop;
    return c;
  end function;
begin
  f <= ffs_masked(d, m);
  g <= ffs_masked(e, m(3 downto 0));
  n <= lead_ones(d);
end architecture;
