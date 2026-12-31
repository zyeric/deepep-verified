import MNFrontAck
import MNSourceP7

/-! Converse at a common cut. Add to a real control read just the
causes from all strictly older versions of its fixed RF source.
The read responses, RF and coherence of the reference are unchanged.
This is a comparison in the versioned-word model. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
variable {a : Input} {u : Run a} {w : Word} {l : L} {i j k : Nat} {f : Nat → Nat}
open CommVerify.EventGraph (Execution Consistent)
open Pulse (Node Writes Reads code number clock)
open Q1.Progress.Evening (Backed)
variable {B : Launch} {v : Pair.Trace B} {c : D} {n : Nat} {X : Execution Node Nat}

def span (v : Pair.Trace B) (n : Nat) : Execution Node Nat :=
  {Pulse.run v n with
    cause := fun a b => Reads v n b ∧
      (Pulse.source v b = a ∨ (Pulse.run v n).coherence a (Pulse.source v b))}

theorem spanShape {p q : Node} (ok : Backed v n) (edge : (span v n).cause p q) :
    Writes v n p ∧ Reads v n q := by
  refine ⟨?_,edge.1⟩
  rcases edge.2 with eq | past
  · rw [← eq]
    exact (Pulse.backed ok edge.1).1
  exact past.1

theorem spanValid (ok : Backed v n) : Consistent (code v n) (span v n) := by
  have ref := Pulse.valid ok
  constructor
  · exact ref.rfIsWrite
  · exact ref.rfSameAddress
  · exact ref.valueAgreement
  · exact fun impossible => False.elim impossible
  · exact fun rd _ _ _ => ⟨Pulse.rd.mp rd,.inl rfl⟩
  · intro p q r first second
    exact False.elim (Pulse.disjoint (spanShape ok second).1 first.1)
  · intro p edge
    exact Pulse.disjoint (spanShape ok edge).1 edge.1
  · exact ref.coherenceTyped
  · exact ref.coherenceTrans
  · exact ref.coherenceIrrefl
  · exact ref.coherenceTotal
  · intro p q _ wr _ edge
    exact False.elim (Pulse.disjoint (Pulse.wr.mp wr) edge.1)
  · exact ref.initializationCoherent
  intro p q edge comm
  cases comm with
  | readsFrom rd => exact Pulse.disjoint (spanShape ok edge).1 (Pulse.rd.mp rd)
  | fromRead _ co =>
    change (Pulse.run v n).coherence (Pulse.source v q) p at co
    rcases edge.2 with eq | before
    · rw [eq] at co
      exact ref.coherenceIrrefl _ co
    exact ref.coherenceIrrefl _ (ref.coherenceTrans before co)

theorem spanBound {p q : Node} (ok : Backed v n)
    (edge : (span v n).cause p q) : clock p < clock q := by
  have earlier := (Pulse.backed ok edge.1).2.2.2
  rcases edge.2 with eq | past
  · exact eq ▸ earlier
  exact Nat.lt_trans past.2.2.2 earlier

theorem cursorReceipt (ok : Backed v n) (lt : i < n)
    (h : Cursor (v.channel c) w l f) (admitted : Admits (v.channel c) w l f)
    (ask : AtRead (v.channel c) i w l) :
    ReceiptAt v n c w l i (f i) (span v n) := by
  have version : Writes v n (.put c w (f i)) :=
    ⟨Nat.le_trans (h.past i) (Nat.le_of_lt lt),h.version i⟩
  refine ⟨lt,ask,version,spanValid ok,rfl,?_,?_⟩
  · intro j smaller issued
    exact ⟨issued,version,rfl,smaller⟩
  obtain ⟨j,birth⟩ := (ok c i lt w l ask).birth
  have matchRead : Pulse.source v (.get c w i l) = .put c w j := Pulse.source_iff.mpr birth
  have cover : f i ≤ j := by
    apply Nat.le_of_not_gt
    intro small
    have paid := (admits_iff h).mp admitted i ask
    rw [← birth.value] at paid
    exact Nat.not_lt_of_ge paid (h.version i j small)
  have read : Reads v n (.get c w i l) := ⟨lt,ask⟩
  refine ⟨read,?_⟩
  rcases Nat.eq_or_lt_of_le cover with eq | before
  · left
    rw [matchRead,eq]
  right
  have sourceWrite := (Pulse.backed ok read).1
  rw [matchRead] at sourceWrite ⊢
  exact ⟨version,sourceWrite,rfl,before⟩

theorem backedOfInterior (cold : v.state 0 = Pair.initial B)
    (src : InteriorSources v n) : Backed v n := by
  intro c i lt w l ask
  have all := (prefixNoJump_iff_interior cold).mpr src
  exact wordSource_iff_seen.mp
    ((prefixNoJump_iff_wordSources cold).mp all i lt c w l ask)

theorem local_iff (cold : v.state 0 = Pair.initial B) (stores : ∀ n, InteriorSources v n) :
    LocalPropagation v ↔ SettledSamples v := by
  refine ⟨LocalPropagation.settled,?_⟩
  intro stable c key lane
  obtain ⟨g,h,fair,admitted⟩ := (all_iff cold).mpr stable c key lane
  refine ⟨g,h,fair,?_⟩
  intro t ask _ _ _
  exact ⟨_,cursorReceipt (backedOfInterior cold (stores (t+1)))
    (Nat.lt_succ_self _) h admitted ask⟩

#assert_proof_axioms spanShape
#assert_proof_axioms spanValid
#assert_proof_axioms spanBound
#assert_proof_axioms cursorReceipt
#assert_proof_axioms backedOfInterior
#assert_proof_axioms local_iff
#print axioms local_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
