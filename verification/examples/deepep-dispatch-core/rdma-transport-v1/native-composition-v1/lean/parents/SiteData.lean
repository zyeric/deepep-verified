import SitePC
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.PC
def observed : Table where
  hdr := 1808
  x := 1822
  idx := 1957
  wt := 1961
  wait := 1995
  join := 1997
  credit := 2027
  finalHead := 2029
  branches := [(1817, 1824), (1827, 1829), (1828, 1826), (1830, 1862), (1834, 1848), (1855, 1862), (1863, 1947), (1869, 1936), (1872, 1899), (1882, 1899), (1891, 1899), (1900, 1936), (1935, 1901), (1938, 1942), (1942, 1947), (1947, 1951), (1953, 1995), (1979, 1995)]
  hdrPC := 41680
  xPC := 42176
  idxPC := 45376
  wtPC := 45440
  putPC := 60368
  fetchPC := 59184
  packLoad := [31344, 32000, 32624, 33632, 34496, 35104, 35712]
  packStore := [31536, 32160, 32768, 34448, 35056, 35664, 35888]
theorem checked : Valid observed := by decide +kernel
theorem paths (v : Use) (cut out : Nat) :
    cut = observed.wait ∨ cut = observed.join → out = observed.credit ∨ out = observed.finalHead →
    ¬CommVerify.Reachable (avoid observed cut) (observed.ptx v) out := passes checked v cut out
theorem shortcut : ¬Valid { observed with branches := [(observed.wt,observed.join)] } := by decide +kernel
#assert_proof_axioms checked
#assert_proof_axioms paths
#assert_proof_axioms shortcut
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.PC
