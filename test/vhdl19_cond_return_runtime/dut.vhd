-- A conditional `return` with a RUN-TIME actual (#2333, the run-time half
-- of #2279 / #2280):
--   * create_recurse(3, b): `return t'(0 => init) when size = 1 else
--     init & create_recurse(size - 1, init)`.  The static condition did not
--     select an arm, the width of each level was guessed, and only element
--     0 was set;
--   * create_rt(n, b)'length of `return nullarray when size = 0 else rv`
--     was not answered.
entity vhdl19_cond_return_runtime is
  port ( b : in bit_vector(1 downto 0);
         o0, o1, o2 : out bit_vector(1 downto 0);
         o : out bit_vector(1 downto 0) );
end entity;
architecture rtl of vhdl19_cond_return_runtime is
  type bvarray is array (natural range <>) of bit_vector(1 downto 0);
  function create_rt (size : natural; init : bit_vector(1 downto 0)) return bvarray is
    constant rv : bvarray(0 to size - 1) := (others => init);
    variable nullarray : bvarray(1 to 0);
  begin
    return nullarray when size = 0 else rv;
  end function;
  function create_recurse (size : natural; init : bit_vector(1 downto 0)) return bvarray is
  begin
    return bvarray'(0 => init) when size = 1 else
           init & create_recurse(size - 1, init);
  end function;
begin
  process (b) is
    variable w3 : bvarray(0 to 2);
  begin
    w3 := create_recurse(3, b);
    o0 <= w3(0);
    o1 <= w3(1);
    o2 <= w3(2);
    if create_rt(1, b)'length = 1 and create_rt(0, b)'length = 0 and create_rt(3, b)'length = 3 then
      o <= b;
    else
      o <= not b;
    end if;
  end process;
end architecture;
