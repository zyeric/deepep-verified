import BMeterClient
import BEarliest

/-! Erasing observations recovers the original evaluator, including the
unsuccessful case. The statement holds for any read-only payload. -/
namespace Q1.Progress.Native.Joint.Meter
variable {B : Launch} {fuel : Nat}

theorem erase {E : Type} (a : Input) (emit : Stream.Select E) (p : Stream.Output E)
    (sites : List Site) (fuel : Nat) :
    (Stream.scan a (done a) emit (order sites) p fuel).last =
      Evaluate.loop a sites p.last fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Stream.scan,Evaluate.loop,show done a p.last.world = p.last.done a from rfl]
    split
    · rfl
    · rw [ih]
      simp only [Stream.update,Locate.step,order,fresh,World.latestValues]

theorem sameProbe (B : Launch) (c : D) (fuel : Nat) :
    (run B c fuel).last =
      Evaluate.probe (B.slice c) (World.initial (B.slice c)) fuel :=
  erase (B.slice c) (watch (B.slice c)) ⟨⟨0,World.initial (B.slice c)⟩,[]⟩ _ fuel

theorem sameSample (B : Launch) (c : D) (fuel : Nat) (label : String) :
    (measure B c fuel).attempts = (Evaluate.evaluate label B c fuel).attempts ∧
    (measure B c fuel).complete = (Evaluate.evaluate label B c fuel).complete := by
  simp only [measure,sameProbe,Evaluate.evaluate]
  exact ⟨True.intro,rfl⟩

theorem sameHorizon (B : Launch) (fuel : Nat) (label : String) :
    horizon B fuel = (Execute.run label B fuel).horizon ∧
      ((∀ c, (measure B c fuel).complete = true) ↔
        (Execute.run label B fuel).complete = true) := by
  simp only [horizon,Execute.run,(sameSample B 0 fuel label).1,(sameSample B 1 fuel label).1,
    Bool.and_eq_true]
  refine ⟨True.intro,⟨fun h => ⟨(sameSample B 0 fuel label).2.symm.trans (h 0),
    (sameSample B 1 fuel label).2.symm.trans (h 1)⟩,?_⟩⟩
  intro both c
  rw [(sameSample B c fuel label).2]
  rcases two c with eq|eq
  · subst c; exact both.1
  · subst c; exact both.2

theorem archived (ok : (Execute.run "Q1" Routed.recorded fuel).complete = true) :
    let v := Execute.actual Routed.recorded
    let n := (Execute.run "Q1" Routed.recorded fuel).horizon
    let steps := (measure Routed.recorded 0 fuel).active ++ (measure Routed.recorded 1 fuel).active
    Recorded v n ∧ steps.Nodup ∧ List.Perm steps (Potential.changes v 0 n) ∧
      (∀ i, i ∈ steps ↔ Advance v (v.offer i).channel i) ∧
      (∀ i, Endpoint.Extendible Routed.recorded (tape v.offer i) (v.state i)) := by
  obtain ⟨eq,agree⟩ := sameHorizon Routed.recorded fuel "Q1"
  obtain ⟨_,_,one,perm,edges⟩ := checked (agree.mpr ok)
  rw [eq] at perm
  exact ⟨Execute.archived ok,one,perm,edges,
    fun i => (Endpoint.feasible (x := Execute.actual _) rfl i).mpr (Endpoint.actual _ i)⟩

#assert_proof_axioms erase
#assert_proof_axioms sameProbe
#assert_proof_axioms sameSample
#assert_proof_axioms sameHorizon
#assert_proof_axioms archived
end Q1.Progress.Native.Joint.Meter
