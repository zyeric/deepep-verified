import NWMerge

/-! Characterization of a single arbitrary cut. Only pairs with
both endpoints present cost an edge. There is no hypothesis that
X itself is the projection of a whole trajectory. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
open CommVerify.EventGraph (Program Execution Consistent Communication)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {A D : Type} {P : Program A D Nat} {X : Execution A Nat}
    {R S : A → A → Prop} {U : Nat → A → Prop} {k : Nat} {a b : A}
local notation "mask" => _root_.W2.Mask.program
local notation "atP" => mask (code P R) (cut U R k)
local notation "baseP" => mask P (U k)

def PaidAt (U : Nat → A → Prop) (k : Nat) (R : A → A → Prop) (X : Execution A Nat) :=
  ∀ a b, U k a → U k b → R a b → X.cause a b

private theorem portEq {x y : Port (Index R)}
    (wx : (atP).access (.inr x) = .write) (wy : (atP).access (.inr y) = .write)
    (same : (atP).address (.inr x) = (atP).address (.inr y)) : x = y := by
  have a0 := (_root_.W2.Mask.wr.mp wx).2
  have b0 := (_root_.W2.Mask.wr.mp wy).2
  cases x <;> cases y <;> try contradiction
  exact congrArg Port.put (Sum.inr.inj same)

theorem buildAt (ok : Consistent baseP X) (bound : PaidAt U k R X) :
    Consistent atP (lift R X) := by
  constructor
  · rintro (r|r) rd
    · exact ok.rfIsWrite rd
    exact _root_.W2.Mask.wr.mpr ⟨(_root_.W2.Mask.rd.mp rd).1,rfl⟩
  · rintro (r|r) rd
    · exact congrArg Sum.inl (ok.rfSameAddress rd)
    exact rfl
  · rintro (r|r) rd
    · exact ok.valueAgreement rd
    exact rfl
  · rintro (a|a) (b|b) ⟨left,right,po⟩
    · exact ok.programOrderCausal ⟨left,right,po⟩
    · cases b with
      | get => contradiction
      | put j => exact .inl (bound a j.val left right po)
    · cases a with
      | put => contradiction
      | get j => exact .inr ⟨po,show 1 < 2 by decide⟩
    contradiction
  · rintro (r|r) rd rel acq sc
    · exact ok.directSyncCausal rd rel acq sc
    have typed := (_root_.W2.Mask.rd.mp rd).2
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
    exact (ne (congrArg Sum.inr (portEq (P := P) (U := U) (k := k) wa wb eq))).elim
  · rintro (a|a) (b|b) wa wb eq path
    · exact ok.causalWritesCoherent wa wb (Sum.inl.inj eq) path
    · cases eq
    · cases eq
    have same := portEq (P := P) (U := U) (k := k) wa wb eq
    subst b
    exact ((before_iff X (.inr a) (.inr a)).mp path).elim
      (ok.causeIrrefl _) (fun h => Nat.lt_irrefl _ h.2)
  · rintro (a|a) (b|b) wa wb eq ⟨live,init⟩ other
    · exact ok.initializationCoherent wa wb (Sum.inl.inj eq) ⟨live,init⟩ other
    · cases eq
    all_goals contradiction
  intro a b path comm
  cases comm with
  | readsFrom rd =>
    cases a with
    | inl a => exact ok.noCommunicationCycle path (.readsFrom rd)
    | inr r =>
      have typed := (_root_.W2.Mask.rd.mp rd).2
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

theorem fitsAt_iff :
    (∃ T, Consistent atP T ∧ Fuse.dataPart T = X) ↔ Consistent baseP X ∧ PaidAt U k R X := by
  constructor
  · rintro ⟨T,ok,rfl⟩
    exact ⟨project ok,fun _ _ live seen => forces ok live seen⟩
  rintro ⟨ok,bound⟩
  exact ⟨_,buildAt ok bound,unchanged R X⟩

theorem leftAt {T : Execution (Event (union R S)) Nat}
    (ok : Consistent (mask (code P (union R S)) (cut U (union R S) k)) T) :
    Consistent atP (lift R (Fuse.dataPart T)) :=
  buildAt (project ok) (fun _ _ left right => (visiblePair ok left right).1)

#assert_proof_axioms portEq
#assert_proof_axioms buildAt
#assert_proof_axioms fitsAt_iff
#assert_proof_axioms leftAt
#print axioms fitsAt_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Receipt
