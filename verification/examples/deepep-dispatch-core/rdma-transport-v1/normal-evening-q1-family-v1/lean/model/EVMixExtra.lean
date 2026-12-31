import EVMix

/-! A weaker return condition for read-only inspections. The actual graph
still contains only paths through the two old causes and the supplied PO
bridges. The enlarged data cause below is a proof bound only.

At a contracted inspection a, every old incoming path factors through
its actual writer π a. A new outgoing path may start there if its writer
already preceded the destination and a strict cut separates the pair.
No new paths out of uncontracted data events are possible. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
open CommVerify.EventGraph (Program Execution Consistent Communication)
open _root_.W2.Mask (Past Backed exactRestriction)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

variable {A B D E : Type}
    {P : Program A D Nat} {X : Execution A Nat}
    {Q : Program B E Nat} {Z : Execution B Nat}
    {L : A → B → Prop} {R : B → A → Prop}
    {U : Nat → A → Prop} {V : Nat → B → Prop} {π : A → A}

structure Projection (P : Program A D Nat) (X : Execution A Nat) (π : A → A) : Prop where
  typed : ∀ a, π a = a ∨ P.access a = .read ∧ X.readsFrom a = π a
  incoming : ∀ a b, X.cause a b → a = π b ∨ X.cause a (π b)

structure Extra (P : Program A D Nat) (X : Execution A Nat)
    (Q : Program B E Nat) (Z : Execution B Nat)
    (L : A → B → Prop) (R : B → A → Prop)
    (U : Nat → A → Prop) (V : Nat → B → Prop) (π : A → A) : Prop where
  valid : Consistent (program P Q L R) (execution X Z L R)
  past : ∀ k, Past (execution X Z L R) (live U V k)
  backed : ∀ k, Backed (program P Q L R) (execution X Z L R) (live U V k)
  leftCause : ∀ a b, (execution X Z L R).cause (.inl a) (.inl b) →
    X.cause a b ∨ X.cause (π a) b
  newer : ∀ a b, (execution X Z L R).cause (.inl a) (.inl b) → ¬ X.cause a b →
    P.access a = .read ∧ X.readsFrom a = π a ∧ X.cause (π a) b ∧
    ∃ k, U k a ∧ ¬ U k b

local notation "G" => program P Q L R
local notation "Y" => execution X Z L R

theorem Extra.restrict (h : Extra P X Q Z L R U V π) (k : Nat) :
    Consistent (_root_.W2.Mask.program G (live U V k))
      (_root_.W2.Mask.execution Y (live U V k)) :=
  (exactRestriction h.valid).mpr (h.backed k)

theorem Extra.leftExact (h : Extra P X Q Z L R U V π) (a b : A) (eq : π a = a) :
    (Y).cause (.inl a) (.inl b) ↔ X.cause a b :=
  ⟨fun path => (h.leftCause a b path).elim id (fun e => eq ▸ e),fun edge => .one edge⟩

private def bound (X : Execution A Nat) (π : A → A) (U : Nat → A → Prop) : Execution A Nat :=
  { X with cause := fun a b => X.cause a b ∨
      X.cause (π a) b ∧ (∀ k, U k b → U k a) ∧ ∃ k, U k a ∧ ¬ U k b }

private theorem stableWrite (proj : Projection P X π) {a b : A}
    (wr : P.access a = .write) (path : (bound X π U).cause a b) : X.cause a b := by
  rcases path with old|⟨path,_⟩
  · exact old
  rcases proj.typed a with eq|⟨rd,_⟩
  · rwa [eq] at path
  have bad := wr.symm.trans rd
  contradiction

private theorem bounded (ok : Consistent P X) (past : ∀ k, Past X (U k))
    (proj : Projection P X π) : Consistent P (bound X π U) := by
  have cut (a b) (path : (bound X π U).cause a b) (k) : U k b → U k a :=
    path.elim (fun e => past k a b e) (fun e => e.2.1 k)
  have compose {a b c} (ab : X.cause a b) (bc : X.cause (π b) c) : X.cause a c := by
    rcases proj.incoming a b ab with eq|earlier
    · rw [eq]
      exact bc
    exact ok.causeTrans earlier bc
  refine ⟨ok.rfIsWrite,ok.rfSameAddress,ok.valueAgreement,fun po => .inl (ok.programOrderCausal po),
    fun rd rel acq sc => .inl (ok.directSyncCausal rd rel acq sc),?_,?_,ok.coherenceTyped,
    ok.coherenceTrans,ok.coherenceIrrefl,ok.coherenceTotal,?_,ok.initializationCoherent,?_⟩
  · intro a b c ab bc
    have down := fun k => fun y : U k c => cut a b ab k (cut b c bc k y)
    rcases ab with old|⟨start,_,k,yes,no⟩
    · rcases bc with old'|extra
      · exact .inl (ok.causeTrans old old')
      exact .inl (compose old extra.1)
    refine .inr ⟨?_,down,k,yes,fun hit => no (cut b c bc k hit)⟩
    exact bc.elim (fun e => ok.causeTrans start e) (fun e => compose start e.1)
  · rintro a (old|⟨_,_,_,yes,no⟩)
    · exact ok.causeIrrefl a old
    exact no yes
  · exact fun wa wb eq path => ok.causalWritesCoherent wa wb eq (stableWrite proj wa path)
  intro a b path comm
  cases comm with
  | readsFrom rd =>
    rcases path with old|⟨back,_⟩
    · exact ok.noCommunicationCycle old (.readsFrom rd)
    rcases proj.typed a with eq|⟨_,rf⟩
    · rw [eq] at back
      exact ok.noCommunicationCycle back (.readsFrom rd)
    change X.cause (π a) (X.readsFrom a) at back
    rw [rf] at back
    exact ok.causeIrrefl _ back
  | fromRead rd co =>
    have wr := (ok.coherenceTyped (a := X.readsFrom b) (b := a) co).2.1
    exact ok.noCommunicationCycle (stableWrite proj wr path) (.fromRead rd co)

/-- Build the very same mixed execution with only the projected return
condition. In particular the bound is absent from the result. -/
theorem projected (ok : Consistent P X) (past : ∀ k, Past X (U k))
    (back : ∀ k, Backed P X (U k)) (proj : Projection P X π)
    (right : Consistent Q Z)
    (ctrl : ∀ a b, Z.cause a b ↔ Q.access b = .read ∧ Z.readsFrom b = a)
    (backRight : ∀ k, Backed Q Z (V k))
    (rfEarly : ∀ r, Q.access r = .read → ∃ k, V k (Z.readsFrom r) ∧ ¬ V k r)
    (coEarly : ∀ a b, Z.coherence a b → ∃ k, V k a ∧ ¬ V k b)
    (publish : ∀ a w, L a w → Q.access w = .write ∧ ∀ k, V k w → U k a)
    (observe : ∀ r b, R r b → Q.access r = .read ∧ ∀ k, U k b → V k r)
    (returns : ∀ a w r b, L a w → Z.readsFrom r = w → R r b → X.cause (π a) b) :
    Extra P X Q Z L R U V π := by
  let T := bound X π U
  have big : Laws P T Q Z L R U V := by
    refine ⟨bounded ok past proj,right,ctrl,?_,back,backRight,rfEarly,coEarly,publish,observe,?_⟩
    · intro k a b path
      exact path.elim (past k a b) (fun e => e.2.1 k)
    intro a w r b pub eq obs
    subst w
    obtain ⟨rd,seen⟩ := observe r b obs
    have sent := (publish _ _ pub).2
    obtain ⟨k,yes,no⟩ := rfEarly r rd
    exact .inr ⟨returns a _ r b pub rfl obs,
      fun t live0 => sent t (backRight t r (seen t live0) rd),
      k,sent k yes,fun live0 => no (seen k live0)⟩
  have sub (a b : A ⊕ B) (path : (Y).cause a b) : (execution T Z L R).cause a b := by
    apply Path.least path (Path T Z L R) _ (fun _ _ _ => Path.chain)
    rintro (a|a) (b|b) e
    · exact .one (.inl e)
    · exact .one e
    · exact .one e
    exact .one e
  have upper (a b) (path : (Y).cause (.inl a) (.inl b)) : T.cause a b :=
    (big.leftCause a b).mp (sub _ _ path)
  refine ⟨?_,fun k a b path => big.past k a b (sub _ _ path),big.backed,?_,?_⟩
  · have good := big.valid
    refine ⟨good.rfIsWrite,good.rfSameAddress,good.valueAgreement,?_,?_,fun p q => Path.chain p q,
      fun a e => good.causeIrrefl a (sub _ _ e),good.coherenceTyped,good.coherenceTrans,
      good.coherenceIrrefl,good.coherenceTotal,fun wa wb eq path =>
        good.causalWritesCoherent wa wb eq (sub _ _ path),good.initializationCoherent,?_⟩
    · rintro (a|b) (c|d) po
      · exact .one (ok.programOrderCausal (a := a) (b := c) po)
      · exact .one po
      · exact .one po
      exact .one (right.programOrderCausal (a := b) (b := d) po)
    · rintro (a|b) rd rel acq sc
      · exact .one (ok.directSyncCausal (r := a) rd rel acq sc)
      exact .one (right.directSyncCausal (r := b) rd rel acq sc)
    intro a b path comm
    apply good.noCommunicationCycle (sub _ _ path)
    cases comm with
    | readsFrom rd => exact .readsFrom rd
    | fromRead rd co => exact .fromRead rd co
  · exact fun a b path => (upper a b path).imp_right And.left
  intro a b path ne
  obtain ⟨ord,_,time⟩ := (upper a b path).resolve_left ne
  rcases proj.typed a with eq|⟨rd,rf⟩
  · rw [eq] at ord
    exact (ne ord).elim
  exact ⟨rd,rf,ord,time⟩

#assert_proof_axioms Extra.restrict
#assert_proof_axioms Extra.leftExact
#assert_proof_axioms projected
#print axioms projected
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
