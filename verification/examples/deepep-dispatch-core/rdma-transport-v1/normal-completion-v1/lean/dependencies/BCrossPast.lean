import BCommonPast

/-! An event already crossed in one prefix cannot acquire a
different position in another continuation, even if looked up later. -/
namespace Q1.Progress.Native.Joint.CommonPast
open Extra.Fifo (Cross submitted landed report)
variable {a : Input} {u v : Run a} {d : D} {r : R} {s : S}
variable {N i j q p l b k z j' p' l' b' k' z' : Nat}

theorem crossPast {f g : Nat → Nat} (eq : ∀ t, t ≤ N → f t = g t) (lt : i < N)
    (hit : Cross f i q) : Cross g i q := by
  rw [Cross,eq i (Nat.le_of_lt lt),eq (i+1) lt] at hit
  exact hit

theorem paidPast {f g : Nat → Nat} (eq : ∀ t, t ≤ N → f t = g t) (lt : i < N)
    (hit : Extra.Fifo.At f i q) : Extra.Fifo.At g i q := by
  rw [Extra.Fifo.At,eq i (Nat.le_of_lt lt),eq (i+1) lt] at hit
  exact hit

theorem sequence (e : CommonPast u v N)
    (x : Sequence u d s r q j p l b k z) (early : z < N)
    (y : Sequence v d s r q j' p' l' b' k' z') :
    p = p' ∧ l = l' ∧ b = b' ∧ k = k' ∧ z = z' := by
  have steps := x.clocks
  have ll : l < N := by omega
  have atL (t) (le : t ≤ N) : landed u d s t = landed v d s t := by
    rw [Extra.Fifo.landed,e.states t le]; rfl
  have atP (t) (le : t ≤ N) : submitted u d s t = submitted v d s t := by
    rw [Extra.Fifo.submitted,e.states t le]; rfl
  have atZ (t) (le : t ≤ N) : report u d s r t = report v d s r t := by
    rw [Extra.Fifo.report,Run.cut,e.states t le]; rfl
  have delivered := y.uniquePost l (crossPast atL ll x.covers)
  subst l'
  have posted := paidPast atP (by omega : p < N) x.endpoint
  rw [atL (l+1) ll] at posted
  exact ⟨y.uniqueSubmit p posted,rfl,
    (e.occur (by omega : b < N) (atInspect x.inspect)).unique (atInspect y.inspect),
    (e.occur (by omega : k < N) (atClose x.route)).unique (atClose y.route),
    y.uniqueStore z (crossPast atZ early x.done)⟩

variable {t t' f f' : Nat}
theorem install (e : CommonPast u v N) (x : Installation u d s q t p l f) (early : f < N)
    (y : Installation v d s q t' p' l' f') : t = t' ∧ p = p' ∧ l = l' ∧ f = f' := by
  have same := ticketUnique x.token y.token (x.identity.trans y.identity.symm)
  have mark := markUnique (e.marked early x.marked.fresh) y.marked.fresh
  subst t' f'
  have steps := x.order
  have steps' := y.order
  refine ⟨rfl,packUnique (e.packed (by omega : p < N) x.pack) y.pack,?_,rfl⟩
  rcases Nat.lt_trichotomy l l' with less|eq|more
  · have h := x.held l' less (Nat.le_of_lt steps'.2)
    rw [CreditBridge.Hold,e.states l' (by omega)] at h
    cases y.acquired.2.symm.trans h
  · exact eq
  · have h := y.held l more (Nat.le_of_lt steps.2)
    rw [CreditBridge.Hold,← e.states l (by omega)] at h
    cases x.acquired.2.symm.trans h

#assert_proof_axioms crossPast
#assert_proof_axioms paidPast
#assert_proof_axioms sequence
#assert_proof_axioms install
end Q1.Progress.Native.Joint.CommonPast
