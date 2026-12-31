import ODSavedHead

/-!
An external log may contain just the two prefix scans actually needed for
an inverse. Correct values at later addresses do not affect this query.
If the full saved columns implement the original forward maps, this local
criterion follows for every actual row without assuming either inverse.
-/
namespace Q1.Progress.Output.ReceiveKey
set_option maxHeartbeats 4200000
set_option maxRecDepth 32768

def FirstHit (raw : List Int) (ordinal index : Nat) : Prop :=
  NormalCombine.select raw index = some ordinal ∧
    ∀ j, j < index → NormalCombine.select raw j ≠ some ordinal

/-- Return both the absolute RDMA ticket within this channel and the
absolute input token within the source. Negative entries are misses. -/
def savedPair (B : Launch) (d c : D) (s : S) (rdma nvl : List Int) (rank : Nat) :
    Option (Nat × Nat) :=
  (inverseHead ((B.slice c).total d s) (NormalCombine.select nvl) rank).bind fun q =>
    (absoluteFromHead B c s rdma q).map fun tok => (q,tok)

variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {n : Nat} {e : Item}
local notation "A" => B.slice e.point.channel
local notation "ordinal" => Inverse.Indices.rank (Inverse.indices B d r e)

theorem readToken_iff (row : Actual v d r n e) (rdma : List Int) :
    absoluteFromHead B e.point.channel e.source rdma e.ticket = some (e.key B).2 ↔
      FirstHit rdma e.ticket e.token := by
  have inside := (((A).mem d e.source e.token).mp row.member).1
  rw [absoluteFromHead,Option.map_eq_some_iff]
  constructor
  · rintro ⟨t,hit,eq⟩
    have same : t = e.token := Nat.add_left_cancel eq
    subst t
    exact ((inverseHead_iff ..).mp hit).2
  · intro found
    exact ⟨e.token,(inverseHead_iff ..).mpr ⟨inside,found⟩,rfl⟩

theorem savedPair_iff (row : Actual v d r n e) (rdma nvl : List Int) :
    savedPair B d e.point.channel e.source rdma nvl ordinal = some (e.ticket,(e.key B).2) ↔
      FirstHit nvl ordinal e.ticket ∧ FirstHit rdma e.ticket e.token := by
  have inside : e.ticket < (A).total d e.source := row.locate ▸ (A).ticket_lt row.member
  rw [savedPair,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q,found,got⟩
    obtain ⟨t,look,eq⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨eq1,eq2⟩ := Prod.mk.inj eq
    subst q t
    exact ⟨((inverseHead_iff ..).mp found).2,(readToken_iff row rdma).mp look⟩
  · rintro ⟨first,second⟩
    exact ⟨e.ticket,(inverseHead_iff ..).mpr ⟨inside,first⟩,
      Option.map_eq_some_iff.mpr ⟨_,(readToken_iff row rdma).mpr second,rfl⟩⟩

/-- Uniqueness comes from the existing source-key lookup at the computed
row. It needs no global execution order across the two senders. -/
theorem secondUnique (row : Actual v d r n e) {q : Nat}
    (inside : q < (A).total d e.source)
    (found : Inverse.second A d r e.source q = some ordinal) : q = e.ticket := by
  obtain ⟨t,mem,loc⟩ := (A).atTicket inside
  rw [Inverse.second_eq mem loc r] at found
  split at found
  · rename_i hit
    have eq := Option.some.inj found
    have key := Output.lookup (B := B) (c := e.point.channel) mem loc hit
    have pos : Output.row B d r e.source e.point.channel q = e.row B d r := by
      exact congrArg (fun j => base B d r e.source e.point.channel + j) eq
    rw [pos,row.source] at key
    have same : e.token = t := Nat.add_left_cancel (Prod.mk.inj (Option.some.inj key)).2
    subst t
    exact loc.symm.trans row.locate
  · contradiction

theorem savedPairOfColumns (row : Actual v d r n e) (rdma nvl : List Int)
    (sender : ∀ t, t < (A).count e.source →
      NormalCombine.select rdma t = Inverse.first A d e.source t)
    (reader : ∀ q, q < (A).total d e.source →
      NormalCombine.select nvl q = Inverse.second A d r e.source q) :
    savedPair B d e.point.channel e.source rdma nvl ordinal = some (e.ticket,(e.key B).2) := by
  have inside : e.ticket < (A).total d e.source := row.locate ▸ (A).ticket_lt row.member
  refine (savedPair_iff row rdma nvl).mpr ⟨⟨?_,?_⟩,
    (readToken_iff row rdma).mp (absoluteFromModelColumn row rdma sender)⟩
  · rw [reader e.ticket inside,Inverse.second_eq row.member row.locate r,ite_eq_left row.action.hit]
    rfl
  · intro q lt found
    have small := Nat.lt_trans lt inside
    exact Nat.ne_of_lt lt (secondUnique row small ((reader q small).symm.trans found))

theorem suffixIgnored :
    inverseHead 4 (NormalCombine.select [-8,0,0,1]) 0 = some 1 ∧
    inverseHead 4 (NormalCombine.select [-1,0]) 0 = some 1 := by decide

theorem earlierChanges :
    inverseHead 4 (NormalCombine.select [0,0,0,1]) 0 = some 0 ∧
    inverseHead 4 (NormalCombine.select [-1,-2]) 0 = none := by decide

#assert_proof_axioms readToken_iff
#assert_proof_axioms savedPair_iff
#assert_proof_axioms secondUnique
#assert_proof_axioms savedPairOfColumns
#assert_proof_axioms suffixIgnored
#assert_proof_axioms earlierChanges
end Q1.Progress.Output.ReceiveKey
