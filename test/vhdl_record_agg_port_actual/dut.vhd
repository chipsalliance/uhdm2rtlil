-- A record aggregate as the actual of a record port (#2331):
-- `port map (r => (a => s, b => n))`.  It was packed at its actuals' widths
-- (4 + 4 bits) and resized to the 36-bit port as one vector, so r.a read
-- the wrong bits.  It takes the formal's record type, as an aggregate
-- assigned to a record signal does (#2191).
package vhdl_record_agg_port_actual_pkg is
    type rec_t is record
        a : bit_vector(3 downto 0);
        b : integer range 0 to 15;
    end record;
end package;

use work.vhdl_record_agg_port_actual_pkg.all;
entity vhdl_record_agg_port_actual_sub is
    port ( r : in rec_t; ya : out bit_vector(3 downto 0); yb : out integer range 0 to 15 );
end entity;
architecture rtl of vhdl_record_agg_port_actual_sub is
begin
    ya <= r.a;
    yb <= r.b;
end architecture;

use work.vhdl_record_agg_port_actual_pkg.all;
entity vhdl_record_agg_port_actual is
    port ( s : in bit_vector(3 downto 0);
           n : in integer range 0 to 15;
           ya : out bit_vector(3 downto 0);
           yb : out integer range 0 to 15 );
end entity;
architecture test of vhdl_record_agg_port_actual is
begin
    u : entity work.vhdl_record_agg_port_actual_sub port map (r => (a => s, b => n), ya => ya, yb => yb);
end architecture;
