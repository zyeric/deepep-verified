import EAMonitorCheck

/-! Observe finite tapes with the original V monitor, independently
of fail-stop admission. Each bit is justified on the same native clock.
Replay covers the credit, active report and close obligations in ReadAt. -/
namespace Q1.Progress.Evening.Monitor
open CreditBridge CreditBridge.Lift Viability

variable {l : Launch} {v : Pair.Trace l}

def memory (x : Machine l) (c d : D) :=
  Screen.unpack (project x c d).monitor

def replayOk (x : Machine l) := decide (∀ c d, (memory x c d).replay = true)
def ready (m : Mode) (x : Machine l) := decide (∀ c d, Screen.accept (memory x c d) m = true)

theorem saved (init : v.state 0 = Pair.initial l) (n c d) :
    memory (observe l (Native.tape v.offer n)) c d = Screen.read (v.channel c) d n := by
  rw [memory,replay init,project_bind]
  exact Screen.unpack_pack _

/-- The stored bit is strict past, before inserting this step's current
endpoint. Level, source, row, destination and channel are all indexed. -/
theorem seen_iff (init : v.state 0 = Pair.initial l) (n c d s k y) :
    (memory (observe l (Native.tape v.offer n)) c d).seen s k y = true ↔
    ∃ j, j < n ∧ Screen.words (v.channel c) d j s k = y := by
  rw [saved init,Screen.member]

theorem reads_iff (init : v.state 0 = Pair.initial l) (n : Nat) :
    replayOk (observe l (Native.tape v.offer n)) = true ↔
      ∀ c d, Reads (v.channel c) d n := by
  rw [replayOk,decide_eq_true_eq]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro d
  rw [saved init,Screen.exactBit]

theorem exact_iff (init : v.state 0 = Pair.initial l) (n : Nat) :
    replayOk (observe l (Native.tape v.offer n)) = true ↔
      ∀ c d, Exact (v.channel c) c d n := by
  rw [reads_iff init]
  exact forall_congr' fun c => forall_congr' fun d =>
    (iffReads (v.channel c) (congrFun init c) c d n).symm

theorem frozen_iff (init : v.state 0 = Pair.initial l) (n : Nat) :
    replayOk (observe l (Native.tape v.offer n)) = true ↔
      Nonempty (Charts v (fun _ _ => true) n) := by
  rw [exact_iff init]
  constructor
  · intro yes
    have charts (c d : D) : Nonempty (Frozen (v.channel c) c d n) := by
      obtain ⟨_,_,paired⟩ := yes c d
      obtain ⟨p,_⟩ := freeze paired
      exact ⟨p⟩
    exact ⟨fun c d _ => Classical.choice (charts c d)⟩
  rintro ⟨p⟩ c d
  exact ⟨_,_,(p c d rfl).last.paired⟩

/-- Infinite coherence is obtained from the indexed ReadAt facts.
No arbitrary selection of unrelated finite histories is concatenated. -/
theorem streams_iff (init : v.state 0 = Pair.initial l) :
    (∀ n, replayOk (observe l (Native.tape v.offer n)) = true) ↔
      Nonempty (∀ c d, Stream (v.channel c) c d) := by
  constructor
  · intro ok
    have reads (c d : D) (i : Nat) : ReadAt (v.channel c) d i :=
      (reads_iff init (i+1)).mp (ok _) c d i (Nat.lt_succ_self _)
    exact ⟨fun c d => stream _ (congrFun init c) c d (reads c d)⟩
  rintro ⟨s⟩ n
  exact (reads_iff init n).mpr fun c d => ((s c d).point n).paired.reads

theorem ready_iff (init : v.state 0 = Pair.initial l) (m : Mode) (n : Nat) :
    ready m (observe l (Native.tape v.offer n)) = true ↔
      PairTest m v (fun _ _ => true) n := by
  rw [ready,decide_eq_true_eq,PairTest]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro d
  rw [saved init,Screen.test (Native.coldChannel v init c)]
  exact ⟨fun h _ => h,fun h => h rfl⟩

theorem history_iff (init : v.state 0 = Pair.initial l) (n : Nat) :
    ready .history (observe l (Native.tape v.offer n)) = true ↔ Reach v n :=
  (ready_iff init .history n).trans (reach_iff init n).symm

/-- The incremental test agrees with the cumulative V bits on every raw list.
Native.extend is used only for carrying the exact tape, not its fairness. -/
theorem raw_iff (l : Launch) (p : List Choice) :
    (enforce l p).isSome = true ↔ ready .history (observe l p) = true := by
  let u := Native.extend l p
  have cold : u.state 0 = Pair.initial l := rfl
  have savedTape : Native.tape u.offer p.length = p := Native.kept p (Pair.choose l)
  have eq := (accepted_iff cold p.length).trans (history_iff cold p.length).symm
  rw [savedTape] at eq
  exact eq

/-- A finite tape can select different raw suffixes for its next step.
The deciding function reads only the list. All four tracks share a single
fair continuation that preserves every supplied choice. -/
theorem list_iff (l : Launch) (p : List Choice) :
    (enforce l p).isSome = true ↔
      ∃ w, JointSuccess .history (Native.extend l p) w (fun _ _ => true) p.length := by
  have cold : (Native.extend l p).state 0 = Pair.initial l := rfl
  have eq := (accepted_iff cold p.length).trans
    ((reach_iff cold p.length).trans (joint_iff cold .history (fun _ _ => true) p.length))
  have tape : Native.tape (Native.extend l p).offer p.length = p := Native.kept p (Pair.choose l)
  rw [tape] at eq
  exact eq

#assert_proof_axioms saved
#assert_proof_axioms seen_iff
#assert_proof_axioms reads_iff
#assert_proof_axioms exact_iff
#assert_proof_axioms frozen_iff
#assert_proof_axioms streams_iff
#assert_proof_axioms ready_iff
#assert_proof_axioms history_iff
#assert_proof_axioms raw_iff
#assert_proof_axioms list_iff
end Q1.Progress.Evening.Monitor
