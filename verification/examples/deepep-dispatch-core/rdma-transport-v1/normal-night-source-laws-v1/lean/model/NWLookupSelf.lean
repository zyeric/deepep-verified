import NWLogBookRF
import NWLogPrefix

/-! A failed lookup in the native record returns the read node itself.
This gives a precise history criterion, with no initial-state assumption. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Backed)
open Q1.Progress.Evening.Monitor.AllWords (record)
open Pulse (Node Reads Writes source)

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {m : Nat}

theorem historyIffNoSelf :
    Backed v m ↔ ∀ r, Reads v m r → (book v).readsFrom r ≠ r := by
  constructor
  · intro h r read eq
    have wr : Writes v m ((book v).readsFrom r) := (Pulse.backed h read).1
    rw [eq] at wr
    exact Pulse.disjoint wr read
  · intro safe c i before w l ask
    have ne : source v (.get c w i l) ≠ .get c w i l :=
      safe (.get c w i l) ⟨before,ask⟩
    cases found : (record (v.channel c) i w).lookup ((v.channel c).values i w l) with
    | none =>
      apply False.elim
      apply ne
      simp only [Pulse.source,found]
    | some j =>
      have pick : source v (.get c w i l) = .put c w j := by
        simp only [Pulse.source,found]
      have birth := Pulse.source_iff.mp pick
      exact ⟨j,birth.earlier,birth.value⟩

/-- No address, graph order, sampled-value, or consistency premise is
needed for this implication beyond a non-self RF at the active loads. -/
theorem historyOfMatchingRF
    (safe : ∀ r, Reads v m r → X.readsFrom r ≠ r)
    (rf : ∀ r, Reads v m r → X.readsFrom r = (book v).readsFrom r) : Backed v m := by
  exact historyIffNoSelf.mpr (fun r read eq => safe r read ((rf r read).trans eq))

theorem tapeIffTypedBookRF :
    Tape v m (part v X m) ↔
      Consistent (issuer v m) (part v X m) ∧
        ∀ r, Reads v m r → X.readsFrom r = (book v).readsFrom r := by
  constructor
  · intro t
    exact ⟨t.valid,fun _ read => (t.synchronizes read).1⟩
  · rintro ⟨ok,rf⟩
    have safe : ∀ r, Reads v m r → X.readsFrom r ≠ r := by
      intro r read eq
      have wr : Writes v m (X.readsFrom r) := Pulse.wr.mp (ok.rfIsWrite (Pulse.rd.mpr read))
      rw [eq] at wr
      exact Pulse.disjoint wr read
    exact tapeOfBackedBookRF (historyOfMatchingRF safe rf) ok rf

/-- Compare RF once at each issued load. No equality of inactive fields.
Consistency can be checked at an unbounded set of cuts of this very X. -/
theorem streamIffCofinalBookRF :
    Stream v X ↔
      (∀ n, ∃ k, n ≤ k ∧ Consistent (issuer v k) (part v X k)) ∧
      ∀ c w i l, AtRead (v.channel c) i w l →
        X.readsFrom (.get c w i l) = (book v).readsFrom (.get c w i l) := by
  constructor
  · intro s
    refine ⟨fun n => ⟨n,Nat.le_refl _,s.cuts n⟩,?_⟩
    intro c w i l ask
    exact (tapeIffTypedBookRF.mp (s.tape (i+1))).2 (.get c w i l) ⟨Nat.lt_succ_self _,ask⟩
  · rintro ⟨ok,rf⟩
    apply stream_iff_cofinalTape.mpr
    intro n
    obtain ⟨k,le,valid⟩ := ok n
    refine ⟨k,le,tapeIffTypedBookRF.mpr ⟨valid,?_⟩⟩
    intro r read
    cases r with
    | put => exact False.elim read
    | get c w i l => exact rf c w i l read.2

#assert_proof_axioms historyIffNoSelf
#assert_proof_axioms historyOfMatchingRF
#assert_proof_axioms tapeIffTypedBookRF
#assert_proof_axioms streamIffCofinalBookRF
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
