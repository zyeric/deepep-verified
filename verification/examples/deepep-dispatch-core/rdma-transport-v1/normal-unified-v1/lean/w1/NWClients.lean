import NWUnified
import NWOpenCases
import NWNegative

namespace Q1.Progress.Output.Dispatch.Late.Night.Examples
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F)
open Entrance Independent
open _root_.W2.Stream (Posting Event prefixAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

/-- A real hit, a miss and exact read values. The device program at
the first successful budget has the same answers as any finite X. -/
theorem seven :
    ∃ m, ∃ h : Q1.Progress.Evening.Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Endpoint z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 1 (.x 7) = some 16 ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      (∀ f, Lookup.answer z.observers 1 1 0 6 f = none) ∧
      ∀ k, m ≤ k → ∀ p : Posting good, ∀ X : Execution (Event p) Nat,
        Consistent (prefixAt Independent.payload.bytes h.cold p k) X →
        Cell X k = Visible z k ∧ (∃ j, Cell X k 0 1 0 6 j (.x 7) 26) ∧
        (∀ f j a, ¬ Cell X k 1 1 0 6 j f a) ∧
        (∀ j, ¬ Cell X k 0 1 0 6 j (.x 7) 16) := by
  obtain ⟨m,h,first,main,_⟩ := (Night.endToEnd Independent.payload ((within_iff B).mpr fits)).1
  let z := W2.Rise.model Independent.payload fits h first.1
  obtain ⟨_,_,_,_,_,firstHit,lastHit,miss⟩ := shape
  have hit := (z.checked.2.1.read 0 1 0 6 (.x 7) 26).mpr
    ⟨lastHit,((DLayout.seedWord B 0 1 0 6 7).trans (by decide +kernel)).symm⟩
  refine ⟨m,h,first,main,(main.schedule m).1.mpr (Nat.le_refl _),
    (z.checked.2.1.read 0 1 0 1 (.x 7) 16).mpr
      ⟨firstHit,((DLayout.seedWord B 0 1 0 1 7).trans (by decide +kernel)).symm⟩,
    hit,fun f => ((z.byKey 1 1 0 6).2 f).mpr miss,?_⟩
  intro k le p X ok
  have done := (first.iff h.cold k).mp le
  refine ⟨main.data.all k p X ok,(Night.lookup z ok done).mpr hit,?_,?_⟩
  · exact fun _ _ _ bad => miss (sound ok bad).1
  intro j bad
  have wrong := (Night.lookup z ok done).mp ⟨j,bad⟩
  rw [hit] at wrong
  contradiction

/-- Even a full output table does not imply legal control reads.
This cut already excludes every successful continuation. -/
theorem rejectedData :
    ∃ k, split.Finished k ∧ Excluded split k ∧
      (∀ fuel m, Online.packed split fuel ≠ (m,.accepted)) ∧
      ∀ p : Posting split, ∀ X : Execution (Event p) Nat,
        Consistent (prefixAt Independent.payload.bytes (v := split) rfl p k) X →
        Cell X k = specification Independent.payload ∧ ∃ j, Cell X k 0 1 0 6 j (.x 7) 26 := by
  obtain ⟨_,_,_,_,_,forbidden,_,⟨n,stop⟩,_⟩ := rejected
  let k := max 23 n
  have done : split.Finished k := Native.persists split rfl stop (Nat.le_max_right _ _)
  refine ⟨k,done,?_,?_,?_⟩
  · intro w same
    exact forbidden w ⟨same.1,fun i lt => same.2 i (Nat.lt_of_lt_of_le lt (Nat.le_max_left _ _))⟩
  · intro fuel m hit
    obtain ⟨_,first,h⟩ := (decision (v := split) rfl fuel m).mp hit
    exact illegalSplit ((terminal_iff h.cold).mpr ⟨m,first.1,h⟩).2
  intro p X ok
  exact ⟨(((finite Independent.payload rfl ok).2.2.2 done).1),
    (publicCell ok done).mpr ⟨Independent.shape.2.2.2.2.2.2.1,
      (DLayout.seedWord B 0 1 0 6 7).trans (by decide +kernel)⟩⟩

theorem one :
    ∃ m, Success (DLayout.seed Probe.one) Probe.fastFits.fits Probe.fast m ∧
      ∀ k, m ≤ k → ∀ p : Posting Probe.fast, ∀ X : Execution (Event p) Nat,
        Consistent (prefixAt (DLayout.seed Probe.one).bytes (v := Probe.fast) rfl p k) X →
        ∀ f : F, ∃ j a, Cell X k 0 0 0 0 j f a := by
  obtain ⟨want,_,cold,good⟩ := smallInput
  obtain ⟨m,win⟩ := (unified (DLayout.seed Probe.one) Probe.fastFits.fits cold).fair.mp good
  refine ⟨m,win,?_⟩
  obtain ⟨_,first,_⟩ := win
  intro k le p X ok f
  obtain ⟨j,hit⟩ := (publicCell (f := f) ok ((first.iff cold k).mp le)).mpr ⟨want,rfl⟩
  exact ⟨j,_,hit⟩

#assert_proof_axioms seven
#assert_proof_axioms rejectedData
#assert_proof_axioms one
#print axioms seven
#print axioms rejectedData
end Q1.Progress.Output.Dispatch.Late.Night.Examples
