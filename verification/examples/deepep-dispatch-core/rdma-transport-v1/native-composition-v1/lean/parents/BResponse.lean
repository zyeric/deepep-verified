import BDilate

/-! A response is measured at calls of its exact, non-idle site.
Global idles cannot create a response or erase a failed request. -/
namespace Q1.Progress.Native.Joint.Alternates
open Extra
variable {a : Input} {c : D} {w u : Run a} {k : Site}
variable {P Q P' Q' : Nat → Prop}

theorem frequent (e : Alternates c w u) (action : k ≠ .idle)
    (same : ∀ i, P (turn c i) ↔ P' i) :
    Often (SameTry w k P) ↔ Often (SameTry u k P') := by
  constructor
  · intro often n
    obtain ⟨j,late,eq,yes⟩ := often (turn c n)
    have actual : side j = c := Classical.byContradiction fun no =>
      action (eq.symm.trans (e.idleAt no).1)
    have step := turnAt j
    rw [actual] at step
    refine ⟨j/2,by unfold turn at *; omega,?_,?_⟩
    · rw [← e.sites,step,eq]
    · exact (same _).mp (by rw [step]; exact yes)
  · intro often n
    obtain ⟨j,late,eq,yes⟩ := often n
    exact ⟨turn c j,by unfold turn; omega,(e.sites j).trans eq,(same _).mpr yes⟩

theorem response (e : Alternates c w u) (action : k ≠ .idle)
    (call : ∀ i, P (turn c i) ↔ P' i) (result : ∀ i, Q (turn c i) ↔ Q' i) :
    Response w k P Q ↔ Response u k P' Q' := by
  have andTry (x : Run a) (p q : Nat → Prop) :
      (fun i => SameTry x k p i ∧ q i) = SameTry x k (fun i => p i ∧ q i) :=
    funext fun i => propext and_assoc
  unfold Response
  rw [e.frequent action call,andTry,andTry]
  exact imp_congr Iff.rfl (e.frequent action (fun i => and_congr (call i) (result i)))

theorem scalar (e : Alternates c w u) (action : k ≠ .idle) (wd l) :
    Scalar w k wd l ↔ Scalar u k wd l := by
  apply e.response action
  · intro i; rw [Reads,e.states]; rfl
  · intro i; rw [Sees,e.loads,e.cuts]; rfl

theorem ordinary (e : Alternates c w u) (h : Ordinary u) : Ordinary w := by
  refine ⟨fun s t d => (e.scalar (by intro x; contradiction) _ _).mpr (h.reserve s t d),?_,?_,?_⟩
  · intro d s
    apply (e.response (k := .submit d s) (by intro x; contradiction) (fun _ => Iff.rfl)
      (P := AnyTime) (Q := sendValue w d s) (Q' := sendValue u d s) ?_).mpr (h.send d s)
    intro i; rw [sendValue,e.states,e.loads]; rfl
  · intro d r
    apply (e.response (k := .receive d r) (by intro x; contradiction) (fun _ => Iff.rfl)
      (P := AnyTime) (Q := recvValue w d r) (Q' := recvValue u d r) ?_).mpr (h.consume d r)
    intro i; rw [recvValue,e.states,e.loads]; rfl
  · intro d r
    exact ⟨(e.scalar (by intro x; contradiction) _ _).mpr (h.owner d r).1,
      fun s => (e.scalar (by intro x; contradiction) _ _).mpr ((h.owner d r).2 s)⟩

theorem base (e : Alternates c w u) (h : Window.Base u) : Window.Base w :=
  ⟨e.workers.mpr h.workers,e.ordinary h.reads,(e.service _).mpr h.transport,
    (e.service _).mpr h.copies⟩

theorem vote (e : Alternates c w u) (d r) : VoteAt w d r ↔ VoteAt u d r := by
  apply e.response (by intro x; contradiction)
  · intro i; rw [Checkpoint.atBoard,e.states]; rfl
  · intro i; rw [Checkpoint.rowResult,e.loads,e.cuts]; rfl

theorem column (e : Alternates c w u) (d r s) :
    Window.Column w d r s ↔ Window.Column u d r s := by
  apply e.response (by intro x; contradiction)
  · intro i; rw [Checkpoint.atBoard,e.states]; rfl
  · intro i; rw [Checkpoint.observed,e.loads,e.cuts]; rfl

theorem missingFlag (e : Alternates c w u) (d r) :
    Window.FlagMiss w d r ↔ Window.FlagMiss u d r := by
  unfold Window.FlagMiss
  rw [← Window.denied,← Window.denied]
  exact not_congr (e.vote d r)

theorem missingColumn (e : Alternates c w u) (d r s) :
    Window.ColumnMiss w d r s ↔ Window.ColumnMiss u d r s := by
  unfold Window.ColumnMiss
  rw [← Window.denied,← Window.denied]
  exact not_congr (e.column d r s)

#assert_proof_axioms frequent
#assert_proof_axioms response
#assert_proof_axioms scalar
#assert_proof_axioms ordinary
#assert_proof_axioms base
#assert_proof_axioms vote
#assert_proof_axioms column
#assert_proof_axioms missingFlag
#assert_proof_axioms missingColumn
end Q1.Progress.Native.Joint.Alternates
