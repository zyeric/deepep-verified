import BLocate

/-! One forward pass over actual offers. The stream contains exactly
the selected entries strictly before the stopping cut, at their native
times. Result construction is parametric in the observation and stop rule. -/
namespace Q1.Progress.Native.Joint.Stream
open Evaluate (Probe)
variable {E : Type} {a : Input}

structure Output (E : Type) where
  last : Probe
  log : List (Nat × E)

abbrev Select (E : Type) := World → Attempt → World → Option E

def add (i : Nat) (entry : Option E) (log : List (Nat × E)) :=
  match entry with
  | some x => (i,x) :: log
  | none => log

theorem added {i n : Nat} {x : E} {entry : Option E} {log : List (Nat × E)} :
    (i,x) ∈ add n entry log ↔ (i = n ∧ entry = some x) ∨ (i,x) ∈ log := by
  cases entry <;> simp [add,eq_comm]

def update (a : Input) (emit : Select E) (o : Attempt) (p : Output E) : Output E :=
  let i := p.last.attempts
  let x := p.last.world
  let y := Locate.step a x o
  ⟨⟨i+1,y⟩,add i (emit x o y) p.log⟩

def scan (a : Input) (stop : World → Bool) (emit : Select E) (offer : Nat → Attempt)
    (p : Output E) : Nat → Output E
  | 0 => p
  | k+1 => if stop p.last.world then p else
      scan a stop emit offer (update a emit (offer p.last.attempts) p) k

def run (a : Input) (stop : World → Bool) (emit : Select E)
    (offer : Nat → Attempt) (x : World) (fuel : Nat) :=
  scan a stop emit offer ⟨⟨0,x⟩,[]⟩ fuel

def event (u : Run a) (emit : Select E) (i : Nat) :=
  emit (u.state i) (u.offer i) (u.state (i+1))

structure Exact (u : Run a) (stop : World → Bool) (emit : Select E) (p : Output E) : Prop where
  pos : p.last.world = u.state p.last.attempts
  earlier : ∀ i, i < p.last.attempts → stop (u.state i) = false
  records : ∀ i x, (i,x) ∈ p.log ↔ i < p.last.attempts ∧ event u emit i = some x

variable {u : Run a} {stop : World → Bool} {emit : Select E} {p : Output E}

theorem next (h : Exact u stop emit p) (more : stop p.last.world ≠ true) :
    Exact u stop emit (update a emit (u.offer p.last.attempts) p) := by
  have edge : Locate.step a p.last.world (u.offer p.last.attempts) =
      u.state (p.last.attempts+1) := by rw [h.pos,Locate.step_eq]
  simp only [update,edge]
  refine ⟨rfl,?_,?_⟩
  · intro i lt
    dsimp only at lt
    by_cases eq : i = p.last.attempts
    · rw [eq,← h.pos]; exact Bool.eq_false_iff.mpr more
    · exact h.earlier _ (by omega)
  · intro i x
    dsimp only
    rw [added,h.records,h.pos]
    by_cases eq : i = p.last.attempts
    · subst i; simp [event]
    · simp [eq]; intro _; omega

theorem sound (h : Exact u stop emit p) (k) :
    let out := scan a stop emit u.offer p k
    Exact u stop emit out ∧ out.last.attempts ≤ p.last.attempts + k ∧
      (out.last.attempts < p.last.attempts + k → stop out.last.world = true) := by
  induction k generalizing p with
  | zero =>
    exact ⟨h,Nat.le_refl _,fun lt => (Nat.lt_irrefl _ lt).elim⟩
  | succ k ih =>
    simp only [scan]
    split
    · rename_i yes
      exact ⟨h,Nat.le_add_right _ _,fun _ => yes⟩
    · rename_i no
      rw [show p.last.attempts+(k+1) =
          (update a emit (u.offer p.last.attempts) p).last.attempts + k by
            simp only [update]; omega]
      exact ih (next h no)

theorem correct (u : Run a) (stop : World → Bool) (emit : Select E) (k : Nat) :
    let out := run a stop emit u.offer (u.state 0) k
    Exact u stop emit out ∧ out.last.attempts ≤ k ∧
      (out.last.attempts < k → stop out.last.world = true) := by
  have start : Exact u stop emit ⟨⟨0,u.state 0⟩,[]⟩ :=
    ⟨rfl,fun i lt => (Nat.not_lt_zero i lt).elim,fun i x => by simp⟩
  simpa only [run,Nat.zero_add] using sound start k

#assert_proof_axioms added
#assert_proof_axioms next
#assert_proof_axioms sound
#assert_proof_axioms correct
end Q1.Progress.Native.Joint.Stream
