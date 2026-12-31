import AHBounds
import AHBreak
import AHEffective

/-! A finite history can be consumed without guessing a second run.
The arbitrary continuation below witnesses inhabitation only. All
conclusions quantify over *every* run with the given offer prefix.
Equality of two final worlds would be insufficient. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}


abbrev Tape (u : Run a) (n : Nat) := (List.range n).map u.offer
abbrev Replay (a : Input) (p : List Attempt) (x : World) :=
  CommVerify.replay (World.tick a) p (World.initial a) = some x

variable {x' y' : World} {p : List Attempt} {o' : Attempt}

theorem stepReplay (h : Replay a p x') (fire : World.tick a o' x' = some y') :
    Replay a (p ++ [o']) y' := by
  have extend {p : List Attempt} {x : World}
      (ok : CommVerify.replay (World.tick a) p x = some x') :
      CommVerify.replay (World.tick a) (p ++ [o']) x = some y' := by
    induction p generalizing x with
    | nil =>
      have eq : x = x' := Option.some.inj ok
      subst x
      simp only [List.nil_append,CommVerify.replay,fire,Option.bind_some]
    | cons head tail ih =>
      simp only [List.cons_append,CommVerify.replay,World.tick,Option.bind_some] at ok ⊢
      exact ih ok
  exact extend h

theorem reachTape (h : World.Reach a x') : ∃ p, Replay a p x' := by
  induction h with
  | initial => exact ⟨[],rfl⟩
  | step _ edge ih =>
    obtain ⟨p,seq⟩ := ih
    obtain ⟨o,fire⟩ := edge
    exact ⟨p ++ [o],stepReplay seq fire⟩

def follow (a : Input) (p : List Attempt) : Run a :=
  driveRun .initial (fun i => p[i]?.getD (fresh .idle))

theorem preserved (a : Input) (p : List Attempt) : Tape (follow a p) p.length = p := by
  apply List.ext_getElem
  · simp [Tape]
  intro i _ lt
  simp only [Tape,List.getElem_map,List.getElem_range]
  change p[i]?.getD (fresh .idle) = p[i]
  rw [List.getElem?_eq_getElem lt]; rfl

theorem sameTape {v : Run a} (start : u.state 0 = v.state 0) (eq : Tape u n = Tape v n) :
    Same u v n := by
  refine ⟨start,?_⟩
  intro i hi
  have h := congrArg (fun p : List Attempt => p[i]?) eq
  simp only [Tape,List.getElem?_map,List.getElem?_range,hi,Option.map_some,
    Option.some.injEq] at h
  exact h

def Exact (u : Run a) (c d : D) (n : Nat) := ∃ t f, Coupled u c d n t f

theorem dichotomy (u : Run a) (init : u.state 0 = World.initial a) (c d : D) (n : Nat) :
    Exact u c d n ∨ ∃ i, i < n ∧ Breaks u d i := by
  induction n with
  | zero => exact .inl ⟨_,_,.initial init⟩
  | succ i ih =>
    rcases ih with ⟨p,f,old⟩ | ⟨j,lt,bad⟩
    · by_cases ok : ReadAt u d i
      · obtain ⟨t,xs,_,_,_,next⟩ := old.step ok
        exact .inl ⟨_,_,next⟩
      exact .inr ⟨i,Nat.lt_succ_self i,breaksAt init old.reads ok⟩
    exact .inr ⟨j,by omega,bad⟩

structure Verdict (u : Run a) (c : D) (n : Nat) : Prop where
  safety : HistorySafe u n
  exactAt : ∀ d, Exact u c d n ↔ Reads u d n
  coverage : ∀ d, Exact u c d n ∨ ∃ i, i < n ∧ Breaks u d i
  effects : ∀ i, i < n → u.cut (i+1) ≠ u.cut i → Visible u i ∨ LocalJoin u i
  recorded : ∀ i, i < n → u.cut (i+1) ≠ u.cut i → (∀ d, Exact u c d n) →
    LocalJoin u i ∨ ∃ d, Exact u c d n ∧ ∀ t fs, Coupled u c d n t fs → Recorded u c d i fs
  goal : Complete a (u.cut n) → ∀ d, Reads u d n → Achieved u c d n

theorem verdict (u : Run a) (init : u.state 0 = World.initial a) (c : D) (n : Nat) :
    Verdict u c n :=
  ⟨safe u init n,fun d => iffReads u init c d n,fun d => dichotomy u init c d n,
    fun _ _ strict => activity strict,fun _ lt strict => effective strict lt,
    fun done d => achieved init c d done⟩

structure Checked (a : Input) (c : D) (p : List Attempt) (x : World) : Prop where
  prefixRun : Replay a p x
  reached : World.Reach a x
  live : ∃ u : Run a, u.state 0 = World.initial a ∧ Tape u p.length = p ∧ u.state p.length = x
  actual : ∀ (u : Run a) (n : Nat), u.state 0 = World.initial a → Tape u n = p →
    u.state n = x ∧ Verdict u c n

theorem checkedHistory (c : D) (ran : Replay a p x') : Checked a c p x' := by
  have actual (u : Run a) (n : Nat) (init : u.state 0 = World.initial a) (eq : Tape u n = p) :
      u.state n = x' ∧ Verdict u c n := by
    have result := verdict u init c n
    have path : CommVerify.replay (World.tick a) (Tape u n) (World.initial a) = some (u.state n) :=
      result.safety.replay
    rw [eq] at path
    exact ⟨Option.some.inj (path.symm.trans ran),result⟩
  exact ⟨ran,CommVerify.replay_reachable _ .initial ran,
    ⟨follow a p,rfl,preserved a p,(actual _ _ rfl (preserved a p)).1⟩,actual⟩

def Slice (l : Launch) (c : D) (p : List Attempt) (x : World) := Checked (l.slice c) c p x

theorem atReach (c : D) (h : World.Reach a x') : ∃ p, Checked a c p x' := by
  obtain ⟨p,run⟩ := reachTape h
  exact ⟨p,checkedHistory c run⟩

theorem Checked.step (h : Checked a c p x') (fire : World.tick a o' x' = some y') :
    Checked a c (p ++ [o']) y' := checkedHistory c (stepReplay h.prefixRun fire)

#assert_proof_axioms dichotomy
#assert_proof_axioms verdict
#assert_proof_axioms checkedHistory
#assert_proof_axioms atReach
#assert_proof_axioms Checked.step
end Q1.Progress.CreditBridge.Lift
