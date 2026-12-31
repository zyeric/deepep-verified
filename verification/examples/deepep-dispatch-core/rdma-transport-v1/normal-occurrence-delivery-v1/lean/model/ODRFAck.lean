import ODRFExpiry

/-! Two sufficient conditions for one fixed execution of the polling graph.
Only actual observations of a given channel, word and lane are compared. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead)
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}

/-- Successive observations cannot go backwards in the issued version order.
This is a separate condition, not assumed by Stream. -/
def RFOrder (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∀ (c : D) (w : Word) (l : L) (i t j k : Nat), i ≤ t →
    AtRead (v.channel c) i w l → AtRead (v.channel c) t w l →
    X.readsFrom (.get c w i l) = .put c w j →
    X.readsFrom (.get c w t l) = .put c w k → j ≤ k

/-- A recurring observer that still uses an obsolete source must eventually
change its source once. The replacement need not be the newest version. -/
def Refresh (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∀ c w l, Often v c w l → ∀ i j p, p ≤ i → j < p → Written v (.put c w p) →
    AtRead (v.channel c) i w l → X.readsFrom (.get c w i l) = .put c w j →
    ∃ t, i ≤ t ∧ AtRead (v.channel c) t w l ∧ X.readsFrom (.get c w t l) ≠ .put c w j

/-- Each positive publication gets one causal delivery to a real read
of a recurring observer. No persistent causal suffix is requested. -/
def OneAck (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∀ c w l, Often v c w l → ∀ p, 0 < p → Written v (.put c w p) →
    ∃ i, p ≤ i ∧ AtRead (v.channel c) i w l ∧ X.cause (.put c w p) (.get c w i l)

theorem retireOfRefresh (s : Stream v X) (order : RFOrder v X) (refresh : Refresh v X) :
    RetireSources v X := by
  intro c w l j p older wr
  apply Classical.byContradiction
  intro fail
  have late (n : Nat) : ∃ i, n ≤ i ∧ AtRead (v.channel c) i w l ∧
      X.readsFrom (.get c w i l) = .put c w j := by
    apply Classical.byContradiction
    intro never
    exact fail ⟨n,fun i ge ask rf => never ⟨i,ge,ask,rf⟩⟩
  have often : Often v c w l := by
    intro n
    obtain ⟨i,ge,ask,_⟩ := late n
    exact ⟨i,ge,ask⟩
  obtain ⟨i,ge,ask,rf⟩ := late p
  obtain ⟨t,it,again,changed⟩ := refresh c w l often i j p ge older wr ask rf
  obtain ⟨k,_,other,_⟩ := s.version (c := c) again
  obtain ⟨u,tu,back,same⟩ := late t
  have lo := order c w l i t j k it ask again rf other
  have hi := order c w l t u k j tu again back other same
  exact changed (other.trans (congrArg (fun y => Pulse.Node.put c w y) (Nat.le_antisymm hi lo)))

theorem retireOfOneAck (s : Stream v X) (order : RFOrder v X) (ack : OneAck v X) :
    RetireSources v X := by
  intro c w l j p older wr
  by_cases often : Often v c w l
  · obtain ⟨i,ge,ask,edge⟩ := ack c w l often p (Nat.lt_of_le_of_lt (Nat.zero_le j) older) wr
    have cover := s.atLeast (c := c) ask ge wr (fun _ => edge)
    obtain ⟨k,born,rf,_⟩ := s.version (c := c) ask
    refine ⟨i,?_⟩
    intro t it again other
    have hi := order c w l i t k j it ask again rf other
    have behind := wr.2 k (Nat.lt_of_le_of_lt hi older)
    exact Nat.not_lt_of_ge (Nat.le_trans cover (Nat.le_of_eq born.value.symm)) behind
  apply Classical.byContradiction
  intro fail
  apply often
  intro n
  apply Classical.byContradiction
  intro never
  exact fail ⟨n,fun i ge ask _ => never ⟨i,ge,ask⟩⟩

#assert_proof_axioms RFOrder
#assert_proof_axioms Refresh
#assert_proof_axioms OneAck
#assert_proof_axioms retireOfRefresh
#assert_proof_axioms retireOfOneAck
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
