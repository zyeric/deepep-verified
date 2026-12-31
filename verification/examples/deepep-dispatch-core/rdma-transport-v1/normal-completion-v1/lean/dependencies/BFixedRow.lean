import BVoteOnce

/-! Same clock through publication, each row, and the grant scan.
The scan interval belongs to the specified issue, not a later one. -/
namespace Q1.Progress.Native.Joint.CommonPast
open CreditBridge (board RangeVote Since)
variable {a : Input} {u v : Run a} {d : D} {s : S} {r : R}
variable {i j m n N q p l b k z w p' l' b' k' z' w' : Nat}

theorem votes (e : CommonPast u v N) (lt : i < N)
    (x : RangeVote u d s r i m) : RangeVote v d s r i m := by
  unfold RangeVote CreditBridge.raw Extra.Fifo.report Run.cut board at x
  rw [e.sites lt,e.states i (Nat.le_of_lt lt),e.loads lt] at x
  exact x

theorem sameVote (e : CommonPast u v N)
    (x : RangeVote u d s r i m) (withinX : Since u d i n) (ix : i < n)
    (y : RangeVote v d s r j m) (withinY : Since v d j n) (jy : j < n)
    (bound : n ≤ N) : i = j :=
  Nat.le_antisymm (oneVisit y withinY (e.votes (Nat.lt_of_lt_of_le ix bound) x) ix)
    (oneVisit x withinX (e.symm.votes (Nat.lt_of_lt_of_le jy bound) y) jy)

theorem ballotEq (e : CommonPast u v N) (limit : j ≤ N)
    (x : Ballot u d s r q m j p l b k z w) (y : Ballot v d s r q m j p' l' b' k' z' w') :
    p = p' ∧ l = l' ∧ b = b' ∧ k = k' ∧ z = z' ∧ w = w' := by
  have steps := x.path.clocks
  obtain ⟨ps,ls,bs,ks,zs⟩ := e.sequence x.path (by omega) y.path
  exact ⟨ps,ls,bs,ks,zs,e.sameVote x.vote x.round x.decision.2 y.vote y.round y.decision.2 limit⟩

theorem copyEq (e : CommonPast u v N) (lt : i < N)
    (x : Copies u d r s i q) (y : Copies v d r s j q) : i = j :=
  (e.occur lt (atCopy x)).unique (atCopy y)

theorem copies (e : CommonPast u v N) (lt : i < N) (x : Copies u d r s i q) :
    Copies v d r s i q := by
  rw [Copies,point,Run.owner,e.states i (Nat.le_of_lt lt),e.events lt] at x
  exact x

#assert_proof_axioms votes
#assert_proof_axioms sameVote
#assert_proof_axioms ballotEq
#assert_proof_axioms copyEq
#assert_proof_axioms copies
end Q1.Progress.Native.Joint.CommonPast
