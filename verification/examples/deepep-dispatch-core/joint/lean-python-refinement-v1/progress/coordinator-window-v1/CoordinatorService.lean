import CoordinatorWindow

namespace N9.CoordinatorWindow
open N9.ForwarderBatch

/-- Only control counters are tracked. Empty announcements, poll states,
observed values and other microstate may still change. -/
def level (q : Cut) (d : Fin 2) (r : Reader) (s : Source) : Fin 10 → Nat
  | 0 => (q.links d s).packed
  | 1 => (q.links d s).published
  | 2 => (q.links d s).issued
  | 3 => (q.links d s).applied
  | 4 => q.reports d r s
  | 5 => (q.retired d r).toNat
  | 6 => (q.exited d).toNat
  | 7 => (q.windows d r).tail
  | 8 => (q.windows d r).done
  | _ => (q.windows d r).head

def reward (q : Cut) : Actor → Nat
  | .pack s => (q.links 0 s).packed + (q.links 1 s).packed
  | .publish d s => (q.links d s).published
  | .forward d r => q.reports d r 0 + q.reports d r 1
  | .retire d r => (q.retired d r).toNat
  | .consume d r => (q.windows d r).done
  | .issue d s => (q.links d s).issued
  | .apply d s => (q.links d s).applied
  | .exit d => (q.exited d).toNat

def Advancing (stream : Nat → Cut) : Prop :=
  ∀ i j, i ≤ j → ∀ d r s k, level (stream i) d r s k ≤ level (stream j) d r s k

/-- Includes eventual useful observation, memory and scheduling service.
An unsuccessful poll counts for nothing. Each actor needs service only
when its sufficient guard remains true forever. -/
def Service (stream : Nat → Cut) : Prop :=
  ∀ a t, (∀ u, t ≤ u → Ready (stream u) a) →
    ∃ u, t ≤ u ∧ reward (stream t) a < reward (stream u) a

private def Stable (P : Nat → Nat → Prop) : Prop :=
  ∃ t, ∀ i j, t ≤ i → t ≤ j → P i j

private theorem stabilize (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (bound : Nat) (upper : ∀ i, f i ≤ bound) :
    Stable (fun i j => f i = f j) := by
  induction bound with
  | zero => exact ⟨0,fun i j _ _ => by have := upper i; have := upper j; omega⟩
  | succ n ih =>
    by_cases hit : ∃ i, f i = n+1
    · obtain ⟨t,eq⟩ := hit
      refine ⟨t,?_⟩
      intro i j hi hj
      have := mono t i hi
      have := mono t j hj
      have := upper i
      have := upper j
      omega
    · exact ih fun i => Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (upper i)
        (fun eq => hit ⟨i,eq⟩))

private theorem allStable {n : Nat} (P : Fin n → Nat → Nat → Prop)
    (each : ∀ k, Stable (P k)) : Stable (fun i j => ∀ k, P k i j) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨t,first⟩ := each 0
    obtain ⟨u,rest⟩ := ih (fun i => P i.succ) (fun i => each i.succ)
    refine ⟨max t u,?_⟩
    intro i j hi hj
    exact Fin.forall_fin_succ.mpr ⟨first i j (by omega) (by omega),rest i j (by omega) (by omega)⟩

private theorem bounded {p q} (v : Valid p q) (d : Fin 2) (r : Reader) (s : Source) :
    ∀ k, level q d r s k ≤ 12 := by
  have w := Batching.reachable (v.valid d r) (v.history d r)
  have := v.total d s
  have := v.posted d s
  have := v.ready d s
  have := v.returned d r s
  have := v.inspected d r s
  have := w.sent
  have := w.observed
  have := w.returned
  have := v.length d r
  have lim : rows r ≤ 12 := by unfold rows; split <;> decide
  have flag : (q.retired d r).toNat ≤ 1 := by cases q.retired d r <;> decide
  have exit : (q.exited d).toNat ≤ 1 := by cases q.exited d <;> decide
  have vacuous (p : Fin 0 → Prop) : (∀ i, p i) ↔ True := ⟨fun _ => trivial,fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ,vacuous]
  change (q.links d s).packed ≤ 12 ∧ (q.links d s).published ≤ 12 ∧
    (q.links d s).issued ≤ 12 ∧ (q.links d s).applied ≤ 12 ∧ q.reports d r s ≤ 12 ∧
    (q.retired d r).toNat ≤ 12 ∧ (q.exited d).toNat ≤ 12 ∧ (q.windows d r).tail ≤ 12 ∧
    (q.windows d r).done ≤ 12 ∧ (q.windows d r).head ≤ 12 ∧ True
  simp only [and_true]; omega

def Same (x y : Cut) := ∀ d r s k, level x d r s k = level y d r s k

private theorem stationary {p stream} (all : ∀ t, Valid p (stream t)) (mono : Advancing stream) :
    Stable (fun i j => Same (stream i) (stream j)) := by
  refine allStable (fun d i j => ∀ r s k, level (stream i) d r s k = level (stream j) d r s k)
    (fun d => ?_)
  refine allStable (fun r i j => ∀ s k, level (stream i) d r s k = level (stream j) d r s k)
    (fun r => ?_)
  refine allStable (fun s i j => ∀ k, level (stream i) d r s k = level (stream j) d r s k)
    (fun s => ?_)
  exact allStable (fun k i j => level (stream i) d r s k = level (stream j) d r s k)
    (fun k => stabilize (fun i => level (stream i) d r s k)
      (fun i j h => mono i j h d r s k) 12 (fun i => bounded (all i) d r s k))

private theorem flag_eq {a b : Bool} (eq : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem sameControls {x y} (same : Same x y) (a : Actor) :
    (Ready x a ↔ Ready y a) ∧ reward x a = reward y a := by
  have links : x.links = y.links := by
    funext d s
    have k := same d 0 s
    have eq : ∀ a b : Link, a.packed = b.packed → a.published = b.published →
        a.issued = b.issued → a.applied = b.applied → a = b := by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp; omega
    exact eq _ _ (k 0) (k 1) (k 2) (k 3)
  have reports : x.reports = y.reports := by funext d r s; exact same d r s 4
  have retired : x.retired = y.retired := by funext d r; exact flag_eq (same d r 0 5)
  have exited : x.exited = y.exited := by funext d; exact flag_eq (same d 0 0 6)
  have tail (d r) : (x.windows d r).tail = (y.windows d r).tail := same d r 0 7
  have done (d r) : (x.windows d r).done = (y.windows d r).done := same d r 0 8
  have head (d r) : (x.windows d r).head = (y.windows d r).head := same d r 0 9
  have equal (d) : offer x d = offer y d := by
    have samples : sample x d = sample y d := by
      funext l r; simp [sample,reports,retired]
    simp [offer,seed,samples,links]
  cases a <;> simp [Ready,reward,links,reports,retired,exited,tail,head,done,equal]

theorem eventuallyComplete {p stream} (all : ∀ t, Valid p (stream t))
    (mono : Advancing stream) (fair : Service stream) :
    ∃ t, ∀ u, t ≤ u → Complete (stream u) := by
  obtain ⟨t,stable⟩ := stationary all mono
  refine ⟨t,?_⟩
  intro u hu
  apply noStall (all u)
  intro actor enabled
  obtain ⟨j,hj,growth⟩ := fair actor u (fun j hj =>
    (sameControls (stable u j hu (by omega)) actor).1.mp enabled)
  exact (Nat.ne_of_lt growth) (sameControls (stable u j hu (by omega)) actor).2

#assert_proof_axioms eventuallyComplete
end N9.CoordinatorWindow
