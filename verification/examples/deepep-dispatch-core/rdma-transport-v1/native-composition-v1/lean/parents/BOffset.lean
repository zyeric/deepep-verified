import BContract

/-! An arbitrary suffix can be joined to a supplied cold prehistory.
Fairness depends only on the tail. The history arguments do not. -/
namespace Q1.Progress.Native.Joint

section Shift
variable {t : Nat} {α : Type} {x y : Nat → α}
variable {a b p q : Nat → Prop}

theorem fixedShift (same : ∀ n, x (t+n) = y n) : Fixed x ↔ Fixed y := by
  constructor
  · rintro ⟨k,eq⟩
    exact ⟨k,fun i j hi hj => by rw [← same,← same j]; exact eq _ _ (by omega) (by omega)⟩
  · rintro ⟨k,eq⟩
    refine ⟨t+k,fun i j hi hj => ?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ j by omega)
    rw [same,same]
    exact eq _ _ (by omega) (by omega)

theorem eventualShift (same : ∀ n, a (t+n) ↔ b n) : Eventually a ↔ Eventually b := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,fun i hi => (same i).mp (h _ (by omega))⟩
  · rintro ⟨k,h⟩
    refine ⟨t+k,fun i hi => ?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
    exact (same l).mpr (h _ (by omega))

theorem weakShift (start : ∀ n, a (t+n) ↔ b n) (endAt : ∀ n, p (t+n) ↔ q n) :
    Weak a p ↔ Weak b q := by
  constructor
  · intro service i h
    obtain ⟨j,le,out⟩ := service (t+i) (by
      intro n lo
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ n by omega)
      exact (start l).mpr (h _ (by omega)))
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ j by omega)
    exact ⟨l,by omega,(endAt l).mp out⟩
  · intro service i h
    obtain ⟨j,le,out⟩ := service i (fun k hk => (start k).mp (h _ (by omega)))
    exact ⟨t+j,by omega,(endAt j).mpr out⟩
end Shift

structure Offset {a : Input} (u v : Run a) (t : Nat) : Prop where
  states : ∀ n, u.state (t+n) = v.state n
  offers : ∀ n, u.offer (t+n) = v.offer n

namespace Offset
variable {a : Input} {u v : Run a} {t : Nat}

theorem cuts (e : Offset u v t) (n : Nat) : u.cut (t+n) = v.cut n :=
  congrArg (fun z : World => z.cut a) (e.states n)

theorem sites (e : Offset u v t) (n : Nat) : u.site (t+n) = v.site n :=
  congrArg Attempt.site (e.offers n)

theorem loads (e : Offset u v t) (n : Nat) : u.values (t+n) = v.values n := by
  rw [Run.values,e.states,e.offers]; rfl

theorem events (e : Offset u v t) (d r n) : u.event d r (t+n) = v.event d r n := by
  rw [Run.event,e.states,e.sites,e.loads]; rfl

theorem service (e : Offset u v t) (k : Kind) : u.FairKind k ↔ v.FairKind k := by
  unfold Run.FairKind
  apply forall_congr'
  intro op
  apply forall_congr'
  intro _
  apply weakShift (t := t)
  · intro n; rw [e.states]
  · intro n; rw [e.sites]

theorem visible (e : Offset u v t) : u.Visible ↔ v.Visible := by
  unfold Run.Visible
  refine forall_congr' fun w => forall_congr' fun l => ?_
  apply imp_congr
  · apply fixedShift (t := t)
    intro n; rw [e.cuts]
  · apply eventualShift (t := t)
    intro n; rw [e.states,e.sites,e.loads,e.cuts]

theorem fair (e : Offset u v t) : u.Fair ↔ v.Fair :=
  ⟨fun h => ⟨(e.service _).mp h.scheduled,e.visible.mp h.visible,
      (e.service _).mp h.delivery,(e.service _).mp h.copies⟩,
   fun h => ⟨(e.service _).mpr h.scheduled,e.visible.mpr h.visible,
      (e.service _).mpr h.delivery,(e.service _).mpr h.copies⟩⟩

#assert_proof_axioms fixedShift
#assert_proof_axioms eventualShift
#assert_proof_axioms weakShift
#assert_proof_axioms cuts
#assert_proof_axioms sites
#assert_proof_axioms loads
#assert_proof_axioms events
#assert_proof_axioms service
#assert_proof_axioms visible
#assert_proof_axioms fair
end Offset
end Q1.Progress.Native.Joint
