import W2RisePlace

/-! Reflection need not hold on the joint cross-component cause.
The two least prefix functions nevertheless coincide pointwise. -/
namespace Q1.Progress.Output.Dispatch.W2.Rise
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO Full
open _root_.W2.Mask (Family entire exactRestriction)
set_option maxRecDepth 49152
set_option maxHeartbeats 5300000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} (q : Supplied u fit h done) {p : Order q.source.g}
    (r : Trim p) (fl : ∀ d, Separate p (q.placed.received d))
local notation "z0" => lifted q r fl

theorem tags : Combined z0 = Combined q := by
  funext i t
  apply propext
  constructor
  · rintro (⟨b,rfl,rfl⟩|⟨d,x,u,ln,op,rfl,rfl⟩)
    · refine .inl ⟨b,?_,rfl⟩
      rcases b with ⟨_,_,_,_,face⟩
      cases face <;> rfl
    refine .inr ⟨d,x,u,ln,op,?_,rfl⟩
    cases op <;> rfl
  rintro (⟨b,rfl,rfl⟩|⟨d,x,u,ln,op,rfl,rfl⟩)
  · refine .inl ⟨b,?_,rfl⟩
    rcases b with ⟨_,_,_,_,face⟩
    cases face <;> rfl
  refine .inr ⟨d,x,u,ln,op,?_,rfl⟩
  cases op <;> rfl

theorem backwardFamily {s} (good : Family (z0).source.g.p (z0).source.g.x (Combined z0) s) :
    Family q.source.g.p q.source.g.x (Combined q) s := by
  have localFamily : Family q.source.g.p r.x (Combined q) s := by
    rw [← tags q r fl]
    exact good
  exact ((r.family_old_program _ _).mp localFamily).1

theorem sameLimits (old : AllCuts q)
    (good : Family q.source.g.p r.x (Combined q) (prefixAt q)) :
    Full.Complete z0 ∧ AllCuts z0 ∧ prefixAt z0 = prefixAt q := by
  have transferred : Family (z0).source.g.p (z0).source.g.x (Combined z0) (prefixAt q) := by
    rw [tags q r fl]
    exact good
  have endAt : Full.Complete z0 := by
    refine ⟨prefixAt q,transferred,?_⟩
    intro k le
    have full : ∀ i, prefixAt q k i := fun _ =>
      Or.inl (Q1.Progress.Native.persists v h.cold done le)
    exact ⟨full,entire full _ _⟩
  have ready := universal z0 endAt
  refine ⟨endAt,ready,?_⟩
  funext k i
  exact propext ⟨ready.least _ transferred (fun _ stop _ => .inl stop) k i,
    old.least _ (backwardFamily q r fl ready.family) (fun _ stop _ => .inl stop) k i⟩

#assert_proof_axioms tags
#assert_proof_axioms backwardFamily
#assert_proof_axioms sameLimits
#print axioms sameLimits
end Q1.Progress.Output.Dispatch.W2.Rise
