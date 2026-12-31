import BContract

/-! Merge two independently chosen real runs. Global choices alternate.
One channel gets its complete original attempt at each turn and the peer
gets the exact fresh idle specified by Choice.atChannel. -/
namespace Q1.Progress.Native.Joint

def turn (c : D) (n : Nat) := 2*n + c.val
def localIndex (c : D) (i : Nat) := (i + (1-c.val)) / 2
def side (i : Nat) : D := ⟨i%2,by omega⟩

theorem selectedTurn (c : D) (n : Nat) : side (turn c n) = c := by
  apply Fin.ext
  change (2*n+c.val)%2 = _
  omega

theorem localTurn (c : D) (n : Nat) : localIndex c (turn c n) = n ∧
    localIndex c (turn c n + 1) = n+1 := by
  unfold turn localIndex; omega

theorem turnAt (i : Nat) : turn (side i) (i/2) = i := by
  change 2*(i/2) + i%2 = i
  omega

structure Alternates {a : Input} (c : D) (w u : Run a) : Prop where
  clock : ∀ i, w.state i = u.state (localIndex c i)
  offers : ∀ n, w.offer (turn c n) = u.offer n
  other : ∀ i, side i ≠ c → w.offer i = fresh .idle

variable {B : Launch}
abbrev LocalRuns (B : Launch) := ∀ c : D, Run (B.slice c)
def nextChoice (runs : LocalRuns B) (i : Nat) := Choice.mk (side i) ((runs (side i)).offer (i/2))

def interleave (runs : LocalRuns B) : Pair.Trace B :=
  { state := fun n c => drive (B.slice c) (Pair.initial B c)
      (fun j => (nextChoice runs j).atChannel c) n
    offer := nextChoice runs
    origin := .initial
    step := fun _ => rfl }

def Started (runs : LocalRuns B) := ∀ c, (runs c).state 0 = World.initial (B.slice c)

theorem turns (runs : LocalRuns B) (c : D) (n) :
    (interleave runs).offer (turn c n) = Choice.mk c ((runs c).offer n) := by
  change Choice.mk (side (turn c n)) ((runs (side (turn c n))).offer (turn c n / 2)) = _
  rw [selectedTurn,show turn c n / 2 = n by unfold turn; omega]

theorem alternating {runs : LocalRuns B} (cold : Started runs) (c : D) :
    Alternates c ((interleave runs).channel c) (runs c) := by
  let v := interleave runs
  let w := v.channel c
  have chosen (n) : w.offer (turn c n) = (runs c).offer n := by
    change ((interleave runs).offer (turn c n)).atChannel c = _
    rw [turns]
    simp [Choice.atChannel]
  have off (i) (h : side i ≠ c) : w.offer i = fresh .idle :=
    ite_eq_right h
  refine ⟨?_,chosen,off⟩
  intro i
  change w.state i = _
  induction i with
  | zero =>
    rw [show localIndex c 0 = 0 by unfold localIndex; omega,cold]
    rfl
  | succ i ih =>
    by_cases h : side i = c
    · have atTurn : i = turn c (i/2) := by rw [← h,turnAt]
      generalize k : i/2 = n at atTurn
      subst i
      have edge := w.step (turn c n)
      rw [chosen,ih,(localTurn c n).1,(runs c).step] at edge
      rw [(localTurn c n).2]
      exact (Option.some.inj edge).symm
    · have eq : localIndex c (i+1) = localIndex c i := by
        have no : i%2 ≠ c.val := fun yes => h (Fin.ext yes)
        unfold localIndex; omega
      rw [eq]
      exact (Pair.isolated (v.step i) c h).trans ih

namespace Alternates
variable {a : Input} {u w : Run a} {c : D}

theorem states (e : Alternates c w u) (n : Nat) : w.state (turn c n) = u.state n := by
  rw [e.clock,(localTurn _ _).1]

theorem sites (e : Alternates c w u) (n : Nat) : w.site (turn c n) = u.site n :=
  congrArg Attempt.site (e.offers n)

theorem cuts (e : Alternates c w u) (n : Nat) : w.cut (turn c n) = u.cut n :=
  congrArg (fun z : World => z.cut a) (e.states n)

theorem loads (e : Alternates c w u) (n : Nat) : w.values (turn c n) = u.values n := by
  rw [Run.values,e.states,e.offers]; rfl

theorem events (e : Alternates c w u) (d r n) : w.event d r (turn c n) = u.event d r n := by
  rw [Run.event,e.states,e.sites,e.loads]; rfl

theorem idleAt (e : Alternates c w u) {i} (h : side i ≠ c) : w.site i = .idle ∧
    w.state (i+1) = w.state i := by
  have quiet : w.site i = .idle := congrArg Attempt.site (e.other i h)
  exact ⟨quiet,Option.some.inj ((w.step i).symm.trans (idle a _ _ quiet))⟩

#assert_proof_axioms selectedTurn
#assert_proof_axioms localTurn
#assert_proof_axioms turnAt
#assert_proof_axioms turns
#assert_proof_axioms alternating
#assert_proof_axioms states
#assert_proof_axioms sites
#assert_proof_axioms cuts
#assert_proof_axioms loads
#assert_proof_axioms events
#assert_proof_axioms idleAt
end Alternates
end Q1.Progress.Native.Joint
