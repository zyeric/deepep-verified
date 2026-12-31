import NWReceiptSeries

/-! Combine independent users of the same receipt mechanism, without
introducing two executions for the existing events. Shared targets use
one private pair even when multiple clients name the same endpoint. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
open CommVerify.EventGraph (Program Execution Consistent Communication)
open _root_.W2.Mask (Past Backed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {A D : Type} {P : Program A D Nat} {X : Execution A Nat}
    {R : A → A → Prop} {U : Nat → A → Prop} {k : Nat} {a b : A}

def union (R S : A → A → Prop) (a b : A) := R a b ∨ S a b

def Fits (P : Program A D Nat) (U : Nat → A → Prop) (R : A → A → Prop)
    (X : Execution A Nat) :=
  ∃ T, Series (code P R) T (cut U R) ∧ Fuse.dataPart T = X

theorem fits_iff : Fits P U R X ↔ Series P X U ∧ Bound R X :=
  series_iff P X U R

variable {S : A → A → Prop}

theorem narrower (h : Fits P U R X) (le : ∀ a b, S a b → R a b) : Fits P U S X := by
  obtain ⟨s,bound⟩ := fits_iff.mp h
  exact fits_iff.mpr ⟨s,fun a b e => bound _ _ (le a b e)⟩

theorem union_iff : Fits P U (union R S) X ↔ Fits P U R X ∧ Fits P U S X := by
  constructor
  · intro h
    exact ⟨narrower h (fun _ _ => Or.inl),narrower h (fun _ _ => Or.inr)⟩
  rintro ⟨l,r⟩
  obtain ⟨s,left⟩ := fits_iff.mp l
  have right := (fits_iff.mp r).2
  exact fits_iff.mpr ⟨s,fun i j e => e.elim (left i j) (right i j)⟩

theorem split {T : Execution (Event (union R S)) Nat}
    (s : Series (code P (union R S)) T (cut U (union R S))) :
    Series P (Fuse.dataPart T) U ∧
    Series (code P R) (lift R (Fuse.dataPart T)) (cut U R) ∧
    Series (code P S) (lift S (Fuse.dataPart T)) (cut U S) := by
  obtain ⟨orig,keys⟩ := forget s
  exact ⟨orig,expand orig (fun a b e => keys a b (.inl e)),
    expand orig (fun a b e => keys a b (.inr e))⟩

theorem visiblePair {T : Execution (Event (union R S)) Nat}
    (ok : Consistent (_root_.W2.Mask.program (code P (union R S))
      (cut U (union R S) k)) T) (la : U k a) (lb : U k b) :
    (R a b → (Fuse.dataPart T).cause a b) ∧ (S a b → (Fuse.dataPart T).cause a b) :=
  ⟨fun e => forces ok la lb (.inl e),fun e => forces ok la lb (.inr e)⟩

#assert_proof_axioms fits_iff
#assert_proof_axioms narrower
#assert_proof_axioms union_iff
#assert_proof_axioms split
#assert_proof_axioms visiblePair
#print axioms union_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
