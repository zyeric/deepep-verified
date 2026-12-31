import LWParameters

/-! The observer event of a consumed row supplies both fields at the same
position. Its source domain can also be checked on the output. The global
token number is the coordinate of the consumed item in the model ledger. -/
namespace Q1.OccurrenceDelivery.HostSample
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal (F K)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Q1.Progress.Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Entrance.Supplied u fit h done) (d : D) (x : Direct.Row v d n)

def readField (f : F) : Nat :=
  q.source.g.x.readValue (DHost.sample (q.observers.host d) x f)

def readIdx (k : K) : Nat := readField q d x (.idx k)
def readWeight (k : K) : Nat := readField q d x (.weight k)

theorem seen (f : F) :
    DHost.Seen q.source.g.x (q.source.m d) (q.observers.host d) (u.bytes d) x f :=
  (q.checked.1.same d x f).2.1

theorem domain : readField q d x .domain = x.item.source.val :=
  (seen q d x .domain).value

/-- The exact natural-valued field follows from the observed writer. A
signed equality alone does not rule out arbitrary out-of-width values. -/
theorem idxRaw (k : K) :
    readIdx q d x k = Nvl.Pack.localize (u.lo d x.r) (u.experts d x.r)
      (u.data x.item.source (x.item.key B).2 (1544+k.val)) := by
  have old := u.field d x.r x.item.source (x.item.key B).2 (.idx k) (by intro e; cases e)
  exact (seen q d x (.idx k)).value.trans
    (congrArg (Nvl.Pack.localize (u.lo d x.r) (u.experts d x.r)) old)

theorem weightRaw (k : K) :
    readWeight q d x k = Nvl.Pack.filterWeight (readIdx q d x k)
      (u.data x.item.source (x.item.key B).2 (1548+k.val)) := by
  have old := u.field d x.r x.item.source (x.item.key B).2 (.weight k) (by intro e; cases e)
  have bits := congrArg (Nvl.Pack.filterWeight ((u.bytes d).value x (.idx k))) old
  have index := congrArg
    (fun i => Nvl.Pack.filterWeight i (u.data x.item.source (x.item.key B).2 (1548+k.val)))
    (seen q d x (.idx k)).value.symm
  exact (seen q d x (.weight k)).value.trans (bits.trans index)

private theorem filteredBound {bits : Nat} (i : Nat) (small : bits < 4294967296) :
    Nvl.Pack.filterWeight i bits < 4294967296 := by
  unfold Nvl.Pack.filterWeight
  split
  · exact Nat.zero_lt_succ _
  exact small

theorem weightBound (k : K) : readWeight q d x k < 4294967296 := by
  rw [weightRaw q d x k]
  exact filteredBound _ (u.top x.item.source (x.item.key B).2 x.actual.eligible.1 k.val k.isLt).2

private theorem localBound {lo width : Nat} (i : Nat) (small : lo + width < 2147483648) :
    Nvl.Pack.admissible (Nvl.Pack.localize lo width i) := by
  unfold Nvl.Pack.localize
  split
  · exact Or.inr (by omega)
  exact Or.inl rfl

theorem idxLegal (k : K) (small : u.lo d x.r + u.experts d x.r < 2147483648) :
    Nvl.Pack.admissible (readIdx q d x k) := by
  rw [idxRaw q d x k]
  exact localBound _ small

theorem fields (k : K) (small : u.lo d x.r + u.experts d x.r < 2147483648) :
    (Nvl.Pack.signed (readIdx q d x k), readWeight q d x k) =
      Nvl.Pack.spec (u.lo d x.r) (u.experts d x.r)
        (Nvl.Pack.signed (u.data x.item.source (x.item.key B).2 (1544+k.val)))
        (u.data x.item.source (x.item.key B).2 (1548+k.val)) :=
  signedHost q d x k small

#assert_proof_axioms seen
#assert_proof_axioms domain
#assert_proof_axioms idxRaw
#assert_proof_axioms weightRaw
#assert_proof_axioms weightBound
#assert_proof_axioms idxLegal
#assert_proof_axioms fields
end
end Q1.OccurrenceDelivery.HostSample
