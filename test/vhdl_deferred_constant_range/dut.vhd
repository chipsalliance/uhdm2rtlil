-- `out bit_vector(c'range)` where c is a DEFERRED package constant (its value
-- is given in the package body): c'range is c's index range, 0 to 2.  The
-- reader found no value for c and the port collapsed to one bit.
package defc_pkg is
  constant c : bit_vector;
end package;

package body defc_pkg is
  constant c : bit_vector := "101";
end package body;

use work.defc_pkg.all;

entity vhdl_deferred_constant_range is
  port (a : in  bit_vector(c'range);
        y : out bit_vector(c'range);
        z : out bit_vector(0 to 2));
end entity;

architecture rtl of vhdl_deferred_constant_range is
begin
  y <= a xor c;
  z <= (a(2) xor c(0)) & (a(0) and c(2)) & (a(1) or c(1));
end architecture;
