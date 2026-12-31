import BAlternate
import BWeak

/-! Simultaneous service of both channels. Supplying every other slot
preserves fairness in both directions and doubles the retry bound. -/
namespace Q1.Progress.Native.Joint.Alternates
open Extra (JointRetry ExactAt)
variable {a : Input} {c : D} {w u : Run a}

theorem service (e : Alternates c w u) (k : Kind) : w.FairKind k ↔ u.FairKind k := by
  constructor
  · intro rules op kind n waits
    obtain ⟨j,le,hit⟩ := rules op kind (turn c n) (by
      intro i hi
      rw [e.clock]
      exact waits _ (by unfold localIndex turn at *; omega))
    have actual : side j = c := by
      apply Classical.byContradiction
      intro ne
      have idle := (e.idleAt ne).1
      rw [hit] at idle
      have waiting := waits n (Nat.le_refl _)
      rw [idle] at waiting
      exact waiting
    have eq := turnAt j
    rw [actual] at eq
    exact ⟨j/2,by unfold turn at *; omega,by change u.site _ = _; rw [← e.sites,eq,hit]⟩
  · intro rules op kind n waits
    obtain ⟨j,le,hit⟩ := rules op kind n (by
      intro i hi
      rw [← e.states]
      exact waits _ (by unfold turn; omega))
    exact ⟨turn c j,by unfold turn; omega,(e.sites j).trans hit⟩

theorem workers (e : Alternates c w u) : w.Workers ↔ u.Workers := by
  rw [Run.workers_iff,Run.workers_iff]
  exact e.service _

theorem visible (e : Alternates c w u) : w.Visible ↔ u.Visible := by
  constructor
  · rintro h wd l ⟨k,fixed⟩
    obtain ⟨n,after⟩ := h wd l ⟨turn c k,by
      intro i j hi hj
      change Word.value (w.cut i) wd = Word.value (w.cut j) wd
      unfold Run.cut
      rw [e.clock,e.clock]
      exact fixed _ _ (by unfold localIndex turn at *; omega) (by unfold localIndex turn at *; omega)⟩
    refine ⟨n,fun i hi asks => ?_⟩
    rw [← e.loads,← e.cuts]
    apply after _ (by unfold turn; omega)
    rw [e.states,e.sites]
    exact asks
  · rintro h wd l ⟨k,fixed⟩
    obtain ⟨n,after⟩ := h wd l ⟨k,by
      intro i j hi hj
      change Word.value (u.cut i) wd = Word.value (u.cut j) wd
      rw [← e.cuts,← e.cuts j]
      exact fixed _ _ (by unfold turn; omega) (by unfold turn; omega)⟩
    refine ⟨turn c n,fun i hi asks => ?_⟩
    by_cases actual : side i = c
    · have eq := turnAt i
      rw [actual] at eq
      have late : n ≤ i/2 := by unfold turn at *; omega
      rw [← eq,e.states,e.sites] at asks
      rw [← eq,e.loads,e.cuts]
      exact after _ late asks
    · unfold Run.values
      exact World.latestLane _ _ _ _ _ (by rw [e.other i actual]; rfl)

theorem fair (e : Alternates c w u) : w.Fair ↔ u.Fair :=
  ⟨fun h => ⟨(e.service _).mp h.scheduled,e.visible.mp h.visible,
      (e.service _).mp h.delivery,(e.service _).mp h.copies⟩,
   fun h => ⟨(e.service _).mpr h.scheduled,e.visible.mpr h.visible,
      (e.service _).mpr h.delivery,(e.service _).mpr h.copies⟩⟩

theorem retry (e : Alternates c w u) {m : Nat} (h : JointRetry u m) : JointRetry w (2*m) := by
  intro i
  by_cases actual : side i = c
  · have eq := turnAt i
    rw [actual] at eq
    obtain ⟨j,lo,hi,op,asks,exactAt⟩ := h (i/2)
    refine ⟨turn c j,by unfold turn at *; omega,by unfold turn at *; omega,?_,?_,?_⟩
    · rw [e.sites,← eq,e.sites,op]
    · intro l
      rw [e.states,e.sites,← eq,e.states,e.sites]
      exact asks l
    · rw [ExactAt,e.loads,e.cuts]
      exact exactAt
  · refine ⟨i,Nat.le_refl _,by omega,rfl,fun _ => rfl,?_⟩
    funext wd l
    unfold Run.values
    exact World.latestLane _ _ _ _ _ (by rw [e.other i actual]; rfl)

#assert_proof_axioms service
#assert_proof_axioms workers
#assert_proof_axioms visible
#assert_proof_axioms fair
#assert_proof_axioms retry
end Q1.Progress.Native.Joint.Alternates
