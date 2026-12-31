import ODReceiveKey

/-! A local inverse for separately observed saved heads. The raw table is
decoded with the Combine convention that any negative cell is a miss. -/
namespace Q1.Progress.Output.ReceiveKey

def inverseHead (bound : Nat) (read : Nat → Option Nat) (ordinal : Nat) : Option Nat :=
  (List.range bound).find? fun i => decide (read i = some ordinal)

/-- The suffix may contain duplicates. The first match is determined
exactly by the indicated cell and the absence of earlier matches. -/
theorem inverseHead_iff (bound : Nat) (read : Nat → Option Nat) (ordinal i : Nat) :
    inverseHead bound read ordinal = some i ↔
    i < bound ∧ read i = some ordinal ∧ ∀ j, j < i → read j ≠ some ordinal := by
  simp only [inverseHead,List.find?_range_eq_some,decide_eq_true_eq,List.mem_range,
    Bool.not_eq_true',decide_eq_false_iff_not]
  exact and_left_comm

theorem inverseHeadOf (bound : Nat) (read : Nat → Option Nat) {i ordinal : Nat}
    (inside : i < bound) (hit : read i = some ordinal)
    (unique : ∀ j, j < bound → read j = some ordinal → j = i) :
    inverseHead bound read ordinal = some i := by
  refine (inverseHead_iff ..).mpr ⟨inside,hit,?_⟩
  intro j lt seen
  exact Nat.ne_of_lt lt (unique j (Nat.lt_trans lt inside) seen)

variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {n : Nat} {e : Item}

local notation "A" => B.slice e.point.channel

def absoluteFromHead (B : Launch) (c : D) (s : S) (raw : List Int)
    (q : Nat) : Option Nat :=
  (inverseHead ((B.slice c).count s) (NormalCombine.select raw) q).map
    fun t => (B.slice c).first s + t

/-- Only the queried saved value must be observed at the target, and only
matching cells need be ruled out as false positives. The slice is fixed. -/
theorem absoluteFromHeadOf (row : Actual v d r n e) (raw : List Int)
    (hit : NormalCombine.select raw e.token = some e.ticket)
    (sound : ∀ t, t < (A).count e.source → NormalCombine.select raw t = some e.ticket →
      t ∈ (A).tokens d e.source ∧ (A).ticket d e.source t = e.ticket) :
    absoluteFromHead B e.point.channel e.source raw e.ticket = some (e.key B).2 := by
  have inside := (((A).mem d e.source e.token).mp row.member).1
  have found := inverseHeadOf ((A).count e.source) (NormalCombine.select raw) inside hit
    (fun t lt claimed => by
      obtain ⟨member, saved⟩ := sound t lt claimed
      exact ticketUnique member row.member (saved.trans row.locate.symm))
  rw [absoluteFromHead, found] <;> rfl

theorem absoluteFromModelColumn (row : Actual v d r n e) (raw : List Int)
    (agrees : ∀ t, t < (A).count e.source →
      NormalCombine.select raw t = Inverse.first A d e.source t) :
    absoluteFromHead B e.point.channel e.source raw e.ticket = some (e.key B).2 := by
  have inside := (((A).mem d e.source e.token).mp row.member).1
  refine absoluteFromHeadOf row raw
    ((agrees e.token inside).trans (Inverse.first_hit row.member row.locate)) ?_
  intro t lt saved
  have query := (agrees t lt).symm.trans saved
  rw [Inverse.first_eq] at query
  split at query
  · rename_i member
    exact ⟨member, Option.some.inj query⟩
  · contradiction

/-- The first lookup is on a source-local column of RDMA tickets (one
reader). The second lookup uses the original source's token-indexed table. -/
def absoluteFromReaderHead (B : Launch) (d c : D) (s : S)
    (rdma nvl : List Int) (rank : Nat) : Option Nat :=
  (inverseHead ((B.slice c).total d s) (NormalCombine.select nvl) rank).bind
    (absoluteFromHead B c s rdma)

theorem absoluteFromReaderHeadOf (row : Actual v d r n e) (rdma nvl : List Int)
    (rdmaHit : NormalCombine.select rdma e.token = some e.ticket)
    (rdmaSound : ∀ t, t < (A).count e.source → NormalCombine.select rdma t = some e.ticket →
      t ∈ (A).tokens d e.source ∧ (A).ticket d e.source t = e.ticket)
    (nvlHit : NormalCombine.select nvl e.ticket = some (Inverse.indices B d r e).rank)
    (nvlInjective : ∀ i j, i < (A).total d e.source → j < (A).total d e.source →
      NormalCombine.select nvl i = some (Inverse.indices B d r e).rank →
      NormalCombine.select nvl j = some (Inverse.indices B d r e).rank → i = j) :
    absoluteFromReaderHead B d e.point.channel e.source rdma nvl (Inverse.indices B d r e).rank =
      some (e.key B).2 := by
  have inside : e.ticket < (A).total d e.source := row.locate ▸ (A).ticket_lt row.member
  have ticket := inverseHeadOf ((A).total d e.source) (NormalCombine.select nvl) inside nvlHit
    (fun j lt agrees => nvlInjective j e.ticket lt inside agrees nvlHit)
  rw [absoluteFromReaderHead, ticket, Option.bind_some]
  exact absoluteFromHeadOf row rdma rdmaHit rdmaSound

#assert_proof_axioms inverseHead_iff
#assert_proof_axioms inverseHeadOf
#assert_proof_axioms absoluteFromHeadOf
#assert_proof_axioms absoluteFromModelColumn
#assert_proof_axioms absoluteFromReaderHeadOf
end Q1.Progress.Output.ReceiveKey
