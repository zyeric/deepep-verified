import NWReceiptLift

/-! An exact characterization of all projected executions of the
strengthened program. A separate implication for a single cut does not
require that cut to have a parent. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
open CommVerify.EventGraph (Program Execution Consistent Communication)
open _root_.W2.Mask (Past Backed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {A D : Type} {P : Program A D Nat} {X : Execution A Nat}
    {R : A → A → Prop} {U : Nat → A → Prop} {k : Nat} {a b : A}

local notation "mask" => _root_.W2.Mask.program
local notation "sub" => _root_.W2.Mask.execution
variable {T : Execution (Event R) Nat}

theorem unmasked (P : Program A D Nat) :
    mask P (fun _ => True) = P := by
  simp [_root_.W2.Mask.program]

theorem top (R : A → A → Prop) :
    cut (fun _ _ => True) R 0 = fun _ => True := by
  funext e
  cases e <;> rfl

theorem fromFull (ok : Consistent (code P R) T) :
    Consistent P (Fuse.dataPart T) ∧ Bound R (Fuse.dataPart T) := by
  have h : Consistent (mask (code P R) (cut (fun _ _ => True) R 0)) T := by
    rw [top,unmasked]
    exact ok
  have valid := project h
  rw [unmasked] at valid
  exact ⟨valid,fun _ _ e => forces h True.intro True.intro e⟩

structure Series (P : Program A D Nat) (X : Execution A Nat) (U : Nat → A → Prop) : Prop where
  valid : Consistent P X
  past : ∀ k, Past X (U k)
  cuts : ∀ k, Consistent (mask P (U k)) (sub X (U k))

theorem expand (s : Series P X U) (order : Bound R X) :
    Series (code P R) (lift R X) (cut U R) := by
  have ok := build s.valid order
  refine ⟨ok,fun k => preserved (s.past k),?_⟩
  intro k
  exact (_root_.W2.Mask.exactRestriction ok).mpr
    (retained ((_root_.W2.Mask.exactRestriction s.valid).mp (s.cuts k)))

theorem forget (s : Series (code P R) T (cut U R)) :
    Series P (Fuse.dataPart T) U ∧ Bound R (Fuse.dataPart T) := by
  obtain ⟨ok,bound⟩ := fromFull s.valid
  refine ⟨⟨ok,?_,fun k => project (s.cuts k)⟩,bound⟩
  intro k a b
  exact s.past k (.inl a) (.inl b)

theorem series_iff (P : Program A D Nat) (X : Execution A Nat) (U : Nat → A → Prop)
    (R : A → A → Prop) :
    (∃ T, Series (code P R) T (cut U R) ∧ Fuse.dataPart T = X) ↔
      Series P X U ∧ Bound R X := by
  constructor
  · rintro ⟨T,s,rfl⟩
    exact forget s
  rintro ⟨s,h⟩
  exact ⟨lift R X,expand s h,unchanged _ _⟩

#assert_proof_axioms unmasked
#assert_proof_axioms top
#assert_proof_axioms fromFull
#assert_proof_axioms expand
#assert_proof_axioms forget
#assert_proof_axioms series_iff
#print axioms series_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
