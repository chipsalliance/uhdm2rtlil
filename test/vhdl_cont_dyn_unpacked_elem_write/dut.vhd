-- Concurrent assignments to non-static-index elements of UNPACKED arrays
-- and of a record field of one (the follow-up of #2594).  Each is the
-- process of IEEE 1076-2019 11.6: the addressed element takes the value,
-- every other element holds.
library ieee; use ieee.std_logic_1164.all;
entity vhdl_cont_dyn_unpacked_elem_write is
  port (wp, rp : in  integer range 0 to 3;
        d      : in  std_logic_vector(7 downto 0);
        n      : in  integer range 0 to 255;
        b      : in  std_logic;
        q      : out std_logic_vector(7 downto 0);
        qn     : out integer range 0 to 255;
        qb     : out std_logic);
end;
architecture rtl of vhdl_cont_dyn_unpacked_elem_write is
  type mem_t is array (0 to 3) of std_logic_vector(7 downto 0);
  type int_t is array (0 to 3) of integer range 0 to 255;
  type rec_t is record f : std_logic; g : std_logic_vector(1 downto 0); end record;
  type rec_arr_t is array (0 to 3) of rec_t;
  signal mem : mem_t;
  signal nums : int_t;
  signal recs : rec_arr_t;
begin
  mem(wp) <= d;
  nums(wp) <= n;
  recs(wp).f <= b;
  q <= mem(rp);
  qn <= nums(rp);
  qb <= recs(rp).f;
end;
