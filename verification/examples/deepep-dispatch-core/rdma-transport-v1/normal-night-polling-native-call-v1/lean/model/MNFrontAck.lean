import MNFrontRun
import MNSource

/-! A local communication check at one real poll. The receipt need
only order earlier versions against one acknowledged write. All other
reads of that comparison need not agree with the native trace. The
stronger common witness is supplied separately for the converse. -/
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

/-- The read endpoint and its response are fixed. In particular a
comparison with a different response is not a receipt for this read. -/
structure ReceiptAt (v : Pair.Trace B) (n : Nat) (c : D) (w : Word) (l : L)
    (i k : Nat) (X : Execution Node Nat) : Prop where
  current : i < n
  ask : AtRead (v.channel c) i w l
  version : Writes v n (.put c w k)
  valid : Consistent (code v n) X
  returns : X.readValue (.get c w i l) = (v.channel c).values i w l
  prior : ∀ j, j < k → Writes v n (.put c w j) →
    X.coherence (.put c w j) (.put c w k)
  sync : X.cause (.put c w k) (.get c w i l)

/-- A candidate RF at this read cannot lie behind the delivered
version, by the cause/from-read cycle, or ahead of the current cut,
by strict writes and the native upper bound. -/
theorem ReceiptAt.source (b : ReceiptAt v n c w l i k X) :
    ∃ j, k ≤ j ∧ j ≤ i ∧ X.readsFrom (.get c w i l) = .put c w j ∧
      Writes v i (.put c w j) ∧ w.value ((v.channel c).cut j) = (v.channel c).values i w l := by
  have rd := Pulse.rd.mpr (show Reads v n (.get c w i l) from ⟨b.current,b.ask⟩)
  have wrote := Pulse.wr.mp (b.valid.rfIsWrite rd)
  have addr : Pulse.key (X.readsFrom (.get c w i l)) = (c,w) := b.valid.rfSameAddress rd
  have val : (v.channel c).values i w l = number v (X.readsFrom (.get c w i l)) :=
    b.returns.symm.trans (b.valid.valueAgreement rd)
  cases h : X.readsFrom (.get c w i l) with
  | get =>
    rw [h] at wrote
    exact False.elim wrote
  | put d key j =>
    rw [h] at addr wrote val
    obtain ⟨ca,wa⟩ := Prod.mk.inj addr
    subst d
    subst key
    have time : j ≤ i := by
      apply Nat.le_of_not_gt
      intro future
      have upper := Q1.Progress.Evening.Interval.upper (v.channel c) i w l
      rw [val] at upper
      exact Nat.not_lt_of_ge upper (wrote.2 i future)
    refine ⟨j,?_,time,rfl,⟨time,wrote.2⟩,val.symm⟩
    apply Nat.le_of_not_gt
    intro older
    apply b.valid.noCommunicationCycle b.sync
    apply CommVerify.EventGraph.Communication.fromRead rd
    rw [h]
    exact b.prior j older wrote

theorem ReceiptAt.lower (b : ReceiptAt v n c w l i k X) :
    w.value ((v.channel c).cut k) ≤ (v.channel c).values i w l := by
  obtain ⟨_,le,_,_,_,value⟩ := b.source
  exact Nat.le_trans (Q1.Progress.Evening.monotone _ _ le) (Nat.le_of_eq value)

/-- An explicit proposal at a real request needs a receipt only if
the acquire cache does not already cover this observer's frontier.
No comparison needs to certify an unused lane or the default path. -/
def Paid (v : Pair.Trace B) (c : D) (w : Word) (l : L) (f : Nat → Nat) :=
  ∀ i, AtRead (v.channel c) i w l → ∀ x, ((v.channel c).offer i).sample l = some x →
    floorAt ((v.channel c).state i) ((v.channel c).site i) w <
      w.value ((v.channel c).cut (f i)) →
    ∃ Y, ReceiptAt v (i+1) c w l i (f i) Y

theorem Paid.admits (q : Paid v c w l f) : Admits (v.channel c) w l f := by
  intro i ask x offered
  by_cases enough : w.value ((v.channel c).cut (f i)) ≤
      floorAt ((v.channel c).state i) ((v.channel c).site i) w
  · exact .inl enough
  obtain ⟨_,b⟩ := q i ask x offered (Nat.lt_of_not_ge enough)
  have low := b.lower
  rw [Q1.Progress.Evening.Interval.value ask,offered,Q1.Progress.Evening.Interval.clip,
    Option.getD_some] at low
  omega

def LocalPropagation (v : Pair.Trace B) :=
  ∀ c w l, ∃ f, Cursor (v.channel c) w l f ∧ Served (v.channel c) w l f ∧ Paid v c w l f

theorem LocalPropagation.settled (h : LocalPropagation v) : SettledSamples v := by
  apply All.settled
  intro c w l
  obtain ⟨f,order,service,b⟩ := h c w l
  exact ⟨f,order,service,b.admits⟩

#assert_proof_axioms ReceiptAt.source
#assert_proof_axioms ReceiptAt.lower
#assert_proof_axioms Paid.admits
#assert_proof_axioms LocalPropagation.settled
#print axioms LocalPropagation.settled
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
