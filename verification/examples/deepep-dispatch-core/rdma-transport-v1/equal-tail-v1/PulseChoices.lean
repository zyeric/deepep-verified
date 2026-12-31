import PulseSafety
import PulsePrune
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Shape

-- Only the NVL projection is quantified. No token value is needed
-- for selecting an ordinal or for the no-overwrite proof.
def Spectrum (s : Shape) :=
  ∀ x old : Body,
  (∀ f, s.Picks f → s.FitsRun x old (s.run x old f) ∧
    ∀ a, s.paid a → (s.run x old f).readsFrom (.see a) = .post (f a)) ∧
  (∀ a, s.paid a → ∀ k, s.eligible a k ↔
    ∃ X, s.FitsRun x old X ∧ X.readsFrom (.see a) = .post k) ∧
  (∃ X, s.FitsRun x old X) ∧
  ∀ X, s.FitsRun x old X → s.Safe x old X ∧
    ∀ a, s.paid a → ∃ k, s.eligible a k ∧ X.readsFrom (.see a) = .post k ∧
      X.cause (.post k) (.see a) ∧ ∀ j, j < a → s.own j ≤ k

end Shape

namespace Shape.Valid
variable {s : Shape} (h : s.Valid)
include h

theorem realize (x old : Body) {f} (sel : s.Picks f) :
    s.FitsRun x old (s.run x old f) :=
  ⟨h.consistent sel x old,h.reports (records sel x old),h.edges sel x old⟩

-- Instantiate the credit-cycle argument on the same events. This also
-- covers the empty scans, even though no store to a data slot occurs.
def control (x old : Body) {X : Execution Op Nat} (r : s.Records X) :
    Prune.Control s (s.program x old) X 2 where
  publish := Op.post
  observe := Op.see
  poll k := Op.poll (s.origin k)
  refund := Op.pay
  tail := .tail
  head := .head
  progress k hk := (h.bounds k hk).1
  room k hk := (h.bounds k hk).2.2.2.2.2.2
  keep k hk enough := by
    have test : ¬s.needHead (k+1) := by simp [needHead,prev];exact enough
    have b := (h.batch _ hk).2.2.2.2.2.2.2.2.2.1
    rw [ite_eq_right test] at b
    exact b.1
  tailWriters := by
    intro w wr addr
    rcases s.writes wr with ⟨k,rfl,hk⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨_,_,rfl,_⟩
    · exact .inr ⟨k,hk,rfl,rfl⟩
    all_goals cases addr
  published := by intros;trivial
  taken a paid := ⟨by simp [program,access,paid],rfl,trivial,r.observed a paid⟩
  scope := by intros;trivial
  headWriters := by
    intro w wr addr
    rcases s.writes wr with ⟨_,rfl,_⟩|⟨a,rfl,pa⟩|⟨_,_,rfl⟩|⟨_,_,rfl,_⟩
    · cases addr
    · exact .inr ⟨a,pa,rfl,rfl⟩
    all_goals cases addr
  sampled k hk positive := by
    obtain ⟨le,req,eq⟩ := (h.batch _ hk).2.2.2.2.2.2.2.2.2.2.1 positive
    have b := Nat.lt_of_le_of_lt le hk
    exact ⟨by simp [program,access,b,req],rfl,(r.retained _ b req).trans eq,.fund _ _ le hk req⟩
  afterRead _ _ pa pb le := .submit _ _ pa pb le

theorem batchAt (j : Nat) (hj : j < s.n) : Prune.Batch s j (s.seen j) := by
  have b := h.place j hj
  exact ⟨b.2.2.2.1,b.2.2.2.2.2.1,fun _ a lt => (h.preceding lt a).1⟩

-- Actual control RF can never consume a publication financed by
-- its own refund. Only earlier grants need a witness window.
theorem possible {x old X} (e : s.FitsRun x old X) {a} (p : s.paid a) :
    ∃ k, s.eligible a k ∧ X.readsFrom (.see a) = .post k ∧
      X.cause (.post k) (.see a) ∧ ∀ j, j < a → s.own j ≤ k := by
  obtain ⟨k,⟨hk,eq⟩,rf,cause,all⟩ := h.sourceOf e.1 e.2.1 p
  have prev : a-1 < a := by have := p.1;omega
  have b := h.batchAt (a-1) (Nat.lt_of_lt_of_le prev p.2.1)
  rw [p.2.2] at b
  have le := (h.control x old (h.retained e.2.1)).priorCredit e.1 b hk rf
  exact ⟨k,⟨hk,eq,Nat.lt_of_le_of_lt le prev⟩,rf,cause,all⟩

theorem spectrum : s.Spectrum := by
  intro x old
  refine ⟨fun f pick => ⟨h.realize x old pick,fun a _ => rfl⟩,?_,
    ⟨_,h.realize x old h.seed⟩,fun X e =>
      ⟨h.safe e,fun _ p => h.possible e p⟩⟩
  intro a pa k
  constructor
  · intro member
    let f := fun b => if b = a then k else (s.row (b-1)).seed
    have sel : s.Picks f := by
      intro b pb
      unfold f
      split
      · subst b;exact member
      · exact h.seed b pb
    refine ⟨_,h.realize x old sel,?_⟩
    change Op.post (f a) = _
    simp [f]
  · rintro ⟨X,e,rf⟩
    obtain ⟨i,c,same,_⟩ := h.possible e pa
    rw [rf] at same
    cases same;exact c

theorem kept {a k} (same : s.eligible a k) (j : Nat)
    (hj : j < s.n) (upper : s.seen j = a) : s.grant k ≤ j := by
  let f := fun b => if b = a then k else (s.row (b-1)).seed
  have pick : s.Picks f := by
    intro b pb
    unfold f
    split
    · subst b;exact same
    · exact h.seed b pb
  let zero : Body := fun _ _ => 0
  let control := h.control zero zero (records pick zero zero)
  apply control.priorCredit (h.consistent pick zero zero) (h.batchAt j hj) same.1
  change Op.post (f (s.seen j)) = Op.post k
  simp [f,upper]

#assert_proof_axioms spectrum
#assert_proof_axioms kept
end Shape.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
