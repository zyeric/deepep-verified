import NWReceiptSeries

/-! Adding ordered-writer edges is safe after the inherited publications
have been installed. Each new outgoing edge starts at a selected writer
and uses its later write, optionally followed by one old cause. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IssueOrder
open CommVerify.EventGraph (Program Execution Consistent Communication)
open _root_.W2.Mask (Past Backed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {A D : Type} {P : Program A D Nat} {X : Execution A Nat}
    {R : A → A → Prop} {U : Nat → A → Prop} {k : Nat} {a b c : A}

structure Inherits (X : Execution A Nat) (R : A → A → Prop) : Prop where
  order : ∀ {a b}, R a b → X.coherence a b
  trans : ∀ {a b c}, R a b → R b c → R a c
  prior : ∀ {a b c}, X.cause a b → R b c → X.cause a c

def extend (X : Execution A Nat) (R : A → A → Prop) :=
  { X with cause := fun a b => X.cause a b ∨ ∃ m, R a m ∧ (m = b ∨ X.cause m b) }

theorem step (e : R a b) : (extend X R).cause a b :=
  .inr ⟨b,e,.inl rfl⟩

theorem after (ok : Consistent P X) (h0 : Inherits X R)
    (old : X.cause a b) (e : (extend X R).cause b c) : X.cause a c := by
  rcases e with next | ⟨m,rel,rfl|next⟩
  · exact ok.causeTrans old next
  · exact h0.prior old rel
  exact ok.causeTrans (h0.prior old rel) next

theorem chain (ok : Consistent P X) (h0 : Inherits X R)
    (l : (extend X R).cause a b) (r : (extend X R).cause b c) :
    (extend X R).cause a c := by
  rcases l with old | ⟨m,rel,rfl|old⟩
  · exact .inl (after ok h0 old r)
  · rcases r with edge | ⟨d,t,tail⟩
    · exact .inr ⟨_,rel,.inr edge⟩
    exact .inr ⟨d,h0.trans rel t,tail⟩
  exact .inr ⟨m,rel,.inr (after ok h0 old r)⟩

theorem coherent (ok : Consistent P X) (h0 : Inherits X R)
    (wa : P.access a = .write) (wb : P.access b = .write)
    (loc : P.address a = P.address b) (hit : (extend X R).cause a b) :
    X.coherence a b := by
  rcases hit with old | ⟨m,rel,rfl|path⟩
  · exact ok.causalWritesCoherent wa wb loc old
  · exact h0.order rel
  obtain ⟨_,wm,same⟩ := ok.coherenceTyped (h0.order rel)
  exact ok.coherenceTrans (h0.order rel) (ok.causalWritesCoherent wm wb (same.symm.trans loc) path)

theorem valid (ok : Consistent P X) (h0 : Inherits X R) :
    Consistent P (extend X R) := by
  refine ⟨ok.rfIsWrite,ok.rfSameAddress,ok.valueAgreement,
    fun e => .inl (ok.programOrderCausal e),
    fun rd rel acq loc => .inl (ok.directSyncCausal rd rel acq loc),
    fun l r => chain ok h0 l r,?_,ok.coherenceTyped,ok.coherenceTrans,ok.coherenceIrrefl,
    ok.coherenceTotal,fun wa wb loc hit => coherent (X := X) (R := R) ok h0 wa wb loc hit,
    ok.initializationCoherent,?_⟩
  · intro a hit
    rcases hit with old|⟨m,rel,tail⟩
    · exact ok.causeIrrefl a old
    have wr := (ok.coherenceTyped (h0.order rel)).1
    exact ok.coherenceIrrefl _ (coherent ok h0 wr wr rfl (.inr ⟨m,rel,tail⟩))
  intro a b hit bad
  cases bad with
  | readsFrom read =>
    rcases hit with old|⟨m,rel,_⟩
    · exact ok.noCommunicationCycle old (.readsFrom read)
    have impossible := (ok.coherenceTyped (h0.order rel)).1.symm.trans read
    contradiction
  | fromRead read later =>
    rcases hit with old|⟨m,rel,rfl|path⟩
    · exact ok.noCommunicationCycle old (.fromRead read later)
    · have impossible := (ok.coherenceTyped (h0.order rel)).2.1.symm.trans read
      contradiction
    exact ok.noOlderSource read path (ok.coherenceTrans later (h0.order rel))

theorem series (s : Receipt.Series P X U) (h0 : Inherits X R)
    (early : ∀ k a b, R a b → U k b → U k a) :
    Receipt.Series P (extend X R) U := by
  refine ⟨valid s.valid h0,?_,?_⟩
  · rintro k a b (e|⟨m,rel,rfl|e⟩) seen
    · exact s.past k _ _ e seen
    · exact early k _ _ rel seen
    exact early k _ _ rel (s.past k _ _ e seen)
  intro k
  exact (_root_.W2.Mask.exactRestriction (valid s.valid h0)).mpr
    ((_root_.W2.Mask.exactRestriction s.valid).mp (s.cuts k))

#assert_proof_axioms step
#assert_proof_axioms after
#assert_proof_axioms chain
#assert_proof_axioms coherent
#assert_proof_axioms valid
#assert_proof_axioms series
#print axioms series
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IssueOrder
