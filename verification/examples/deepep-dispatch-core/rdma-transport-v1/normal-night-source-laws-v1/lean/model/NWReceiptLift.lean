import NWReceipt

/-! Existence proof, using the old target as the anchor of an auxiliary
release and its unique acquire. The order below serves only to realize a
witness. No reflection requirement on arbitrary consistent comparisons. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
open CommVerify.EventGraph (Program Execution Consistent Communication)
open _root_.W2.Mask (Past Backed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {A D : Type} {P : Program A D Nat} {X : Execution A Nat}
    {R : A → A → Prop} {U : Nat → A → Prop} {k : Nat} {a b : A}

def anchor : Event R → A
  | .inl a => a
  | .inr e => (name e).val

def rank : Event R → Nat
  | .inl _ => 2
  | .inr (.put _) => 0
  | .inr (.get _) => 1

def lex (X : Execution A Nat) (a b : Event R) :=
  X.cause (anchor a) (anchor b) ∨ (anchor a = anchor b ∧ rank a < rank b)

def before (X : Execution A Nat) : Event R → Event R → Prop
  | .inl a, .inl b => X.cause a b
  | x, y => lex X x y

theorem before_iff (X : Execution A Nat) (i j : Event R) :
    before X i j ↔ lex X i j := by
  cases i <;> cases j
  · exact ⟨Or.inl,fun h => h.resolve_right (fun e => Nat.lt_irrefl 2 e.2)⟩
  all_goals exact Iff.rfl

theorem beforeTrans (ok : Consistent P X) {i j k : Event R}
    (l : before X i j) (r : before X j k) : before X i k := by
  rw [before_iff] at l r ⊢
  rcases l with l|⟨x,t⟩ <;> rcases r with r|⟨y,u⟩
  · exact .inl (ok.causeTrans l r)
  · left; rw [← y]; exact l
  · left; rw [x]; exact r
  exact .inr ⟨x.trans y,Nat.lt_trans t u⟩

def lift (R : A → A → Prop) (X : Execution A Nat) : Execution (Event R) Nat where
  readsFrom
    | .inl r => .inl (X.readsFrom r)
    | .inr e => .inr (.put (name e))
  readValue := Sum.elim X.readValue (fun _ => 1)
  coherence := Fuse.separate X.coherence (fun _ _ => False)
  cause := before X

theorem unchanged (R : A → A → Prop) (X : Execution A Nat) :
    Fuse.dataPart (lift R X) = X := rfl

def Bound (R : A → A → Prop) (X : Execution A Nat) :=
  ∀ a b, R a b → X.cause a b

theorem visibleAt (y : Event R) : cut U R k y ↔ U k (anchor y) := by
  cases y <;> exact Iff.rfl

theorem preserved (h : Past X (U k)) : Past (lift R X) (cut U R k) := by
  intro i j path
  rw [visibleAt,visibleAt]
  rcases (before_iff X i j).mp path with step|⟨e,_⟩
  · exact h _ _ step
  rw [e]
  exact id

theorem retained (h : Backed P X (U k)) : Backed (code P R) (lift R X) (cut U R k) := by
  rintro (a|a)
  · exact h a
  cases a <;> exact fun p _ => p

/-- The controls at a destination are a private one-writer cell. -/
theorem build (ok : Consistent P X) (bound : Bound R X) :
    Consistent (code P R) (lift R X) := by
  constructor
  · rintro (r|r) rd
    · exact ok.rfIsWrite rd
    exact rfl
  · rintro (r|r) rd
    · exact congrArg Sum.inl (ok.rfSameAddress rd)
    exact rfl
  · rintro (r|r) rd
    · exact ok.valueAgreement rd
    exact rfl
  · rintro (a|a) (b|b) po
    · exact ok.programOrderCausal po
    · cases b with
      | get => contradiction
      | put j => exact .inl (bound _ _ po)
    · cases a with
      | put => contradiction
      | get j => exact .inr ⟨po,show 1 < 2 by decide⟩
    contradiction
  · rintro (r|r) rd rel acq sc
    · exact ok.directSyncCausal rd rel acq sc
    cases r with
    | put => contradiction
    | get j => exact .inr ⟨rfl,show 0 < 1 by decide⟩
  · exact fun left right => beforeTrans ok left right
  · intro a hit
    exact ((before_iff X a a).mp hit).elim (ok.causeIrrefl _) (fun h => Nat.lt_irrefl _ h.2)
  · rintro (a|a) (b|b) co
    · obtain ⟨l,r,same⟩ := ok.coherenceTyped (a := a) (b := b) co
      exact ⟨l,r,congrArg Sum.inl same⟩
    all_goals contradiction
  · rintro (a|a) (b|b) (d|d) left right
    · exact ok.coherenceTrans left right
    all_goals contradiction
  · rintro (a|a)
    · exact ok.coherenceIrrefl a
    exact id
  · rintro (a|a) (b|b) wa wb eq ne
    · exact ok.coherenceTotal wa wb (Sum.inl.inj eq) (fun hit => ne (congrArg Sum.inl hit))
    · cases eq
    · cases eq
    cases a <;> cases b <;> try contradiction
    exact (ne (congrArg (fun t => Sum.inr (Port.put t)) (Sum.inr.inj eq))).elim
  · rintro (a|a) (b|b) wa wb eq path
    · exact ok.causalWritesCoherent wa wb (Sum.inl.inj eq) path
    · cases eq
    · cases eq
    have same : a = b := by
      cases a <;> cases b <;> try contradiction
      exact congrArg Port.put (Sum.inr.inj eq)
    subst b
    exact ((before_iff X (.inr a) (.inr a)).mp path).elim
      (ok.causeIrrefl _) (fun h => Nat.lt_irrefl _ h.2)
  · rintro (a|a) (b|b) wa wb eq init other
    · exact ok.initializationCoherent wa wb (Sum.inl.inj eq) init other
    · cases eq
    all_goals contradiction
  intro a b path comm
  cases comm with
  | readsFrom rd =>
    cases a with
    | inl a => exact ok.noCommunicationCycle path (.readsFrom rd)
    | inr r =>
      cases r with
      | put => contradiction
      | get j =>
        rcases path with edge|⟨_,lt⟩
        · exact ok.causeIrrefl _ edge
        exact Nat.not_lt_zero _ lt
  | fromRead rd co =>
    cases a <;> cases b
    · exact ok.noCommunicationCycle path (.fromRead rd co)
    all_goals contradiction

#assert_proof_axioms before_iff
#assert_proof_axioms beforeTrans
#assert_proof_axioms unchanged
#assert_proof_axioms visibleAt
#assert_proof_axioms preserved
#assert_proof_axioms retained
#assert_proof_axioms build
#print axioms build
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
