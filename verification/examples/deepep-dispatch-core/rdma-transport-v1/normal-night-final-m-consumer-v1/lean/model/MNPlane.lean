import NWReceiptSeries
import EVRows

/-! Regular writes of a mixed program decompose by address, at any cut.
Private publication addresses are allocated by target. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
open CommVerify.EventGraph (Program)
open EveningC.Fields (regularAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
variable {A B D E : Type} (P : Program A D Nat) (Q : Program B E Nat)
    (L : A → B → Prop) (R : B → A → Prop)
    (U : Nat → A → Prop) (V : Nat → B → Prop) (k : Nat)
local notation "maskP" => _root_.W2.Mask.program
local notation "mix0" => maskP (Fuse.program P Q L R) (Fuse.live U V k)

theorem left (a : A ⊕ B) (l : D) : regularAt mix0 a (.inl l) ↔
    ∃ b, a = .inl b ∧ regularAt (maskP P (U k)) b l := by
  cases a with
  | inr b =>
    constructor
    · rintro ⟨_,_,eq⟩
      change Sum.inr (Q.address b) = (Sum.inl l : D ⊕ E) at eq
      cases eq
    rintro ⟨_,eq,_⟩
    cases eq
  | inl a =>
    constructor
    · rintro ⟨wr,reg,eq⟩
      exact ⟨a,rfl,wr,reg,Sum.inl.inj eq⟩
    rintro ⟨b,eq,wr,reg,loc⟩
    have equal : a = b := Sum.inl.inj eq
    subst b
    exact ⟨wr,reg,congrArg Sum.inl loc⟩

theorem right (a : A ⊕ B) (l : E) : regularAt mix0 a (.inr l) ↔
    ∃ b, a = .inr b ∧ regularAt (maskP Q (V k)) b l := by
  cases a with
  | inl b =>
    constructor
    · rintro ⟨_,_,eq⟩
      change Sum.inl (P.address b) = (Sum.inr l : D ⊕ E) at eq
      cases eq
    rintro ⟨_,eq,_⟩
    cases eq
  | inr a =>
    constructor
    · rintro ⟨wr,reg,eq⟩
      exact ⟨a,rfl,wr,reg,Sum.inr.inj eq⟩
    rintro ⟨b,eq,wr,reg,loc⟩
    have equal : a = b := Sum.inr.inj eq
    subst b
    exact ⟨wr,reg,congrArg Sum.inr loc⟩

variable (J : A → A → Prop)
local notation "extended" => maskP (Receipt.code P J) (Receipt.cut U J k)

theorem original (a : Receipt.Event J) (l : D) : regularAt extended a (.inl l) ↔
    ∃ b, a = .inl b ∧ regularAt (maskP P (U k)) b l :=
  left P (Receipt.wire _) (Receipt.send J) (Receipt.take J) U (Receipt.front U J) k a l

theorem privatePort (a : Receipt.Event J) (l : Receipt.Index J) :
    regularAt extended a (.inr l) ↔ a = .inr (.put l) ∧ U k l.val := by
  have view := right P (Receipt.wire _) (Receipt.send J) (Receipt.take J) U (Receipt.front U J) k a l
  refine view.trans ?_
  constructor
  · rintro ⟨b,rfl,wr,_,loc⟩
    obtain ⟨live,write⟩ := _root_.W2.Mask.wr.mp wr
    cases b with
    | get j =>
      change CommVerify.EventGraph.Access.read = .write at write
      contradiction
    | put j =>
      change j = l at loc
      subst j
      exact ⟨rfl,live⟩
  rintro ⟨rfl,on⟩
  exact ⟨.put l,rfl,_root_.W2.Mask.wr.mpr ⟨on,rfl⟩,fun init => init.2,rfl⟩

#assert_proof_axioms left
#assert_proof_axioms right
#assert_proof_axioms original
#assert_proof_axioms privatePort
#print axioms privatePort
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
