import ProgressCut

namespace Q1.Progress

/-! Only finite families of bounded counters stabilize. The scan phase,
the polled column, samples and failed CAS attempts need not stabilize. -/

def Eventually (P : Nat → Prop) : Prop := ∃ t, ∀ u, t ≤ u → P u

def Fixed {α : Type} (f : Nat → α) : Prop := ∃ t, ∀ i j, t ≤ i → t ≤ j → f i = f j

theorem Eventually.and {P Q : Nat → Prop} (hp : Eventually P) (hq : Eventually Q) :
    Eventually (fun t => P t ∧ Q t) := by
  obtain ⟨u,h⟩ := hp
  obtain ⟨v,k⟩ := hq
  exact ⟨max u v,fun i hi => ⟨h i (by omega),k i (by omega)⟩⟩

theorem Eventually.fin {n : Nat} (P : Fin n → Nat → Prop)
    (each : ∀ k, Eventually (P k)) : Eventually (fun i => ∀ k, P k i) := by
  induction n with
  | zero => exact ⟨0,fun _ _ k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := (each 0).and (ih (fun k => P k.succ) (fun k => each k.succ))
    exact ⟨t,fun i hi => Fin.forall_fin_succ.mpr (h i hi)⟩

namespace Fixed
variable {α β : Type}

theorem nat {f : Nat → Nat} (mono : ∀ t, f t ≤ f (t+1))
    (n : Nat) (bound : ∀ t, f t ≤ n) : Fixed f := by
  have le (i j : Nat) (h : i ≤ j) : f i ≤ f j := by
    induction h with
    | refl => exact Nat.le_refl _
    | step h ih => exact Nat.le_trans ih (mono _)
  induction n with
  | zero => exact ⟨0,fun i j _ _ => by have := bound i; have := bound j; omega⟩
  | succ n ih =>
    by_cases peak : ∃ t, f t = n+1
    · obtain ⟨t,e⟩ := peak
      refine ⟨t,fun i j hi hj => ?_⟩
      have := le t i hi
      have := le t j hj
      have := bound i
      have := bound j
      omega
    · exact ih fun i => Nat.le_of_lt_succ ((Nat.lt_of_le_of_ne (bound i)) (fun e => peak ⟨i,e⟩))

theorem bool {f : Nat → Bool} (mono : ∀ t, f t = true → f (t+1) = true) : Fixed f := by
  have b : Fixed (fun i => (f i).toNat) := by
    refine nat ?_ 1 ?_
    · intro i
      cases h : f i
      · exact Nat.zero_le _
      · rw [mono i h]; decide
    · intro i; cases f i <;> decide
  obtain ⟨t,h⟩ := b
  refine ⟨t,fun i j hi hj => ?_⟩
  have eq := h i j hi hj
  cases ei : f i <;> cases ej : f j <;> simp [ei,ej] at eq ⊢

theorem pair {x : Nat → α} {y : Nat → β} (hx : Fixed x) (hy : Fixed y) :
    Fixed (fun t => (x t,y t)) := by
  obtain ⟨t,h⟩ := hx
  obtain ⟨u,k⟩ := hy
  refine ⟨max t u,fun i j hi hj => ?_⟩
  dsimp only
  rw [h i j (by omega) (by omega),k i j (by omega) (by omega)]

theorem of_eq {x : Nat → α} {y : Nat → β} (hx : Fixed x)
    (same : ∀ i j, x i = x j → y i = y j) : Fixed y := by
  obtain ⟨t,h⟩ := hx
  exact ⟨t,fun i j hi hj => same i j (h i j hi hj)⟩

theorem fin {n} {x : Nat → Fin n → α} (each : ∀ i, Fixed (fun t => x t i)) :
    Fixed x := by
  have one (i : Fin n) : Eventually (fun t => ∀ j, t ≤ j → x t i = x j i) := by
    obtain ⟨t,h⟩ := each i
    exact ⟨t,fun u hu j hj => h u j hu (by omega)⟩
  obtain ⟨t,all⟩ := Eventually.fin _ one
  exact ⟨t,fun i j hi hj => funext fun k =>
    (all t (Nat.le_refl _) k i hi).symm.trans (all t (Nat.le_refl _) k j hj)⟩

end Fixed

structure Link.Grows (x y : Link) : Prop where
  ready : x.ready ≤ y.ready
  sent : x.sent ≤ y.sent
  published : x.published ≤ y.published
  issued : x.issued ≤ y.issued
  applied : x.applied ≤ y.applied

structure Port.Grows (x y : Port) : Prop where
  report : ∀ s, x.report s ≤ y.report s
  posted : x.postedInputs ≤ y.postedInputs
  retired : x.retired = true → y.retired = true
  tail : x.tail ≤ y.tail
  done : x.done ≤ y.done
  head : x.head ≤ y.head

structure Grows (x y : Cut) : Prop where
  joined : ∀ s, x.joined s = true → y.joined s = true
  link : ∀ d s, (x.link d s).Grows (y.link d s)
  port : ∀ d r, (x.port d r).Grows (y.port d r)
  exited : ∀ d, x.exited d = true → y.exited d = true

theorem Valid.chain {a q} (v : Valid a q) (d r s) :
    (q.link d s).applied ≤ (q.link d s).issued ∧
    (q.link d s).issued ≤ (q.port d r).report s ∧
    (q.port d r).report s ≤ (q.link d s).published ∧
    (q.link d s).published ≤ (q.link d s).sent ∧
    (q.link d s).sent ≤ (q.link d s).ready ∧
    (q.link d s).ready ≤ a.total d s :=
  ⟨(v.links d s).landed,v.issued d r s,v.inspected d r s,
    (v.links d s).visible,(v.links d s).submitted,(v.links d s).readyBound⟩

theorem Port.Bounds.limit {a d r x} (b : Port.Bounds a d r x) :
    x.head ≤ x.done ∧ x.done ≤ x.tail ∧ x.tail ≤ a.rows d r := by
  obtain ⟨w,hw,h₁,h₂,h₃⟩ := b.window
  have ww := N9.Batching.reachable (a.policy_valid d r) hw
  rw [h₁,h₂,h₃]
  exact ⟨ww.returned,ww.observed,ww.sent⟩

variable {a : Input} {q : Nat → Cut}

theorem stableLink (ok : ∀ t, Valid a (q t)) (mono : ∀ t, Grows (q t) (q (t+1))) (d s) :
    Fixed fun t => (q t).link d s := by
  have m (t) := (mono t).link d s
  have b (t) := (ok t).chain d 0 s
  have h₁ := Fixed.nat (f := fun t => ((q t).link d s).ready) (fun t => (m t).ready)
    (a.total d s) (fun t => (ok t).links d s |>.readyBound)
  have h₂ := Fixed.nat (f := fun t => ((q t).link d s).sent) (fun t => (m t).sent)
    (a.total d s) (fun t => by have := b t; omega)
  have h₃ := Fixed.nat (f := fun t => ((q t).link d s).published) (fun t => (m t).published)
    (a.total d s) (fun t => by have := b t; omega)
  have h₄ := Fixed.nat (f := fun t => ((q t).link d s).issued) (fun t => (m t).issued)
    (a.total d s) (fun t => by have := b t; omega)
  have h₅ := Fixed.nat (f := fun t => ((q t).link d s).applied) (fun t => (m t).applied)
    (a.total d s) (fun t => by have := b t; omega)
  apply (h₁.pair (h₂.pair (h₃.pair (h₄.pair h₅)))).of_eq
  intro i j eq
  generalize (q i).link d s = x, (q j).link d s = y at eq ⊢
  cases x; cases y; simpa using eq

theorem stablePort (ok : ∀ t, Valid a (q t)) (mono : ∀ t, Grows (q t) (q (t+1))) (d r) :
    Fixed fun t => (q t).port d r := by
  have m (t) := (mono t).port d r
  have b (t) := (ok t).owners d r |>.limit
  have h₁ : Fixed (fun t => ((q t).port d r).report) := by
    refine Fixed.fin fun s => Fixed.nat (fun t => (m t).report s) (a.total d s) ?_
    intro t
    have := (ok t).chain d r s
    omega
  have h₂ := Fixed.nat (f := fun t => ((q t).port d r).postedInputs)
    (fun t => (m t).posted) (a.total d 0 + a.total d 1) (fun t => by
      have h := ((ok t).owners d r).posted
      unfold Port.seen at h
      have := (ok t).chain d r 0
      have := (ok t).chain d r 1
      omega)
  have h₃ := Fixed.bool (f := fun t => ((q t).port d r).retired) (fun t => (m t).retired)
  have h₄ := Fixed.nat (f := fun t => ((q t).port d r).tail) (fun t => (m t).tail)
    (a.rows d r) (fun t => (b t).2.2)
  have h₅ := Fixed.nat (f := fun t => ((q t).port d r).done) (fun t => (m t).done)
    (a.rows d r) (fun t => by have := b t; omega)
  have h₆ := Fixed.nat (f := fun t => ((q t).port d r).head) (fun t => (m t).head)
    (a.rows d r) (fun t => by have := b t; omega)
  apply (h₁.pair (h₂.pair (h₃.pair (h₄.pair (h₅.pair h₆))))).of_eq
  intro i j eq
  generalize (q i).port d r = x, (q j).port d r = y at eq ⊢
  cases x; cases y; simpa using eq

theorem stable (ok : ∀ t, Valid a (q t)) (mono : ∀ t, Grows (q t) (q (t+1))) :
    Fixed q := by
  have h₁ : Fixed (fun t => (q t).joined) := Fixed.fin fun s =>
    Fixed.bool (fun i => (mono i).joined s)
  have h₂ : Fixed (fun t => (q t).link) := Fixed.fin fun d => Fixed.fin (stableLink ok mono d)
  have h₃ : Fixed (fun t => (q t).port) := Fixed.fin fun d => Fixed.fin (stablePort ok mono d)
  have h₄ : Fixed (fun t => (q t).exited) := Fixed.fin fun d =>
    Fixed.bool (fun i => (mono i).exited d)
  apply (h₁.pair (h₂.pair (h₃.pair h₄))).of_eq
  intro i j eq
  generalize q i = x, q j = y at eq ⊢
  cases x; cases y; simpa using eq

/-- Optional abstract interface, kept separate from per-attempt fairness.
An always enabled guard need only force *some* change in effective work. -/
def Service (a : Input) (q : Nat → Cut) : Prop :=
  ∀ k t, (∀ u, t ≤ u → Ready a (q u) k) → ∃ u, t ≤ u ∧ q t ≠ q u

theorem eventuallyComplete (ok : ∀ t, Valid a (q t)) (mono : ∀ t, Grows (q t) (q (t+1)))
    (service : Service a q) : Eventually (fun i => Complete a (q i)) := by
  obtain ⟨t,h⟩ := stable ok mono
  refine ⟨t,fun i hi => noStall (ok i) ?_⟩
  intro k enabled
  obtain ⟨j,hj,diff⟩ := service k i (fun j hj => h i j hi (by omega) ▸ enabled)
  exact diff (h i j hi (by omega))

#assert_proof_axioms stable
#assert_proof_axioms eventuallyComplete
end Q1.Progress
