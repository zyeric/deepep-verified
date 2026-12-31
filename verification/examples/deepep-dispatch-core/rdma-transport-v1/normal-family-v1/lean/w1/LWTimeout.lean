import LWFairness

/-! Exact three-way interpretation of a timeout on a specified cold
execution. Only the existing one-pass monitor cursor is inspected.
Quantification over continuations includes nonfair runs. A prefix
can force success, force failure at a recorded tick, or admit both. -/
namespace Q1.Progress.Output.Dispatch.Late.Timeout
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (Provider)
open Q1.Progress.Evening.Monitor.AllWords (Cursor atTime)
set_option maxRecDepth 32768
set_option maxHeartbeats 3800000
variable {B : Launch} {v z : Pair.Trace B} {i m n : Nat}

inductive Verdict
  | accepted
  | rejected (tick : Nat)
  | pending
  deriving DecidableEq, Repr

def complete (x : Cursor B) : Bool :=
  decide (∀ c, Complete (B.slice c)
    ((Q1.Progress.Evening.Monitor.channel x.ledger.current c).state.cut (B.slice c)))

def inspect (x : Cursor B) : Verdict :=
  match x.strict with
  | some i => .rejected i
  | none => if complete x then .accepted else .pending

def check (B : Launch) (p : List Choice) := inspect (Q1.Progress.Evening.Monitor.AllWords.run B p)

def status (v : Pair.Trace B) (n : Nat) := check B (Native.tape v.offer n)

theorem resume (B : Launch) (p q : List Choice) :
    check B (p ++ q) = inspect (q.foldl Q1.Progress.Evening.Monitor.AllWords.step
      (Q1.Progress.Evening.Monitor.AllWords.run B p)) := by
  rw [check,Q1.Progress.Evening.Monitor.AllWords.resume]

theorem complete_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    complete (atTime v n) = true ↔ Done v n := by
  rw [complete,decide_eq_true_eq,(Q1.Progress.Evening.Monitor.AllWords.correct cold n).ledger]
  change (∀ c, Complete (B.slice c)
    ((Q1.Progress.Evening.Monitor.channel (Q1.Progress.Evening.Monitor.bindAt v n) c).state.cut
      (B.slice c))) ↔ _
  constructor
  · intro h c
    have eq := h c
    rw [Q1.Progress.Evening.Monitor.AllWords.world] at eq
    exact eq
  intro h c
  rw [Q1.Progress.Evening.Monitor.AllWords.world]
  exact h c

/-- The observed terminal state determines a finished prefix at this
same cut, not just the existence of some later successful trajectory. -/
theorem finish_iff (cold : v.state 0 = Pair.initial B) (n : Nat) : Done v n ↔ v.Finished n := by
  refine ⟨?_,fun h => h.complete⟩
  intro done
  have stays (j : Nat) (le : n ≤ j) : v.state j = v.state n :=
    funext fun c => (v.channel c).stays (i := n) (done c) j le
  obtain ⟨m,other⟩ := v.actualFinish cold (terminalFair done)
  have state : v.state m = v.state n :=
    (other.stays (max m n) (Nat.le_max_left _ _)).symm.trans
      (stays _ (Nat.le_max_right _ _))
  refine ⟨?_,Native.allChannels v cold n,done,
    fun c d r => (v.channel c).account (congrFun cold c) d r ((done c).retired d r),
    ?_,?_,?_,stays⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    have yes : ((v.state 0 0).scan 0).exited = true := (done 0).exited 0
    rw [cold] at yes
    exact Bool.false_ne_true yes
  · rw [← state]; exact other.drained
  · rw [← state]; exact other.inputs
  · rw [← state]; exact other.returned

theorem accept (cold : v.state 0 = Pair.initial B) (n : Nat) :
    status v n = .accepted ↔ Provider v n ∧ v.Finished n := by
  rw [← Q1.Progress.Evening.Monitor.AllWords.provider_iff cold n,
    ← finish_iff cold n,← complete_iff cold n]
  change inspect (atTime v n) = _ ↔ _
  unfold inspect
  cases (atTime v n).strict <;> cases complete (atTime v n) <;> simp

theorem reject (cold : v.state 0 = Pair.initial B) (n i : Nat) :
    status v n = .rejected i ↔ i < n ∧ Provider v i ∧ Fault v i := by
  rw [← alarm_iff cold n i]
  change inspect (atTime v n) = _ ↔ _
  unfold inspect
  cases (atTime v n).strict <;> cases complete (atTime v n) <;> simp

theorem pending (cold : v.state 0 = Pair.initial B) (n : Nat) :
    status v n = .pending ↔ Provider v n ∧ ¬ v.Finished n := by
  rw [← Q1.Progress.Evening.Monitor.AllWords.provider_iff cold n,
    ← finish_iff cold n,← complete_iff cold n]
  change inspect (atTime v n) = _ ↔ _
  unfold inspect
  cases (atTime v n).strict <;> cases complete (atTime v n) <;> simp

/-- An admissible continuation for *every* prefix, including a broken
one. Its offers from n onward are idle, so it cannot turn a nonterminal
state into a terminal one. -/
def pause (v : Pair.Trace B) (n : Nat) : Pair.Trace B where
  state i := v.state (min i n)
  offer i := if i < n then v.offer i else ⟨0,fresh .idle⟩
  origin := by
    change Pair.Reach B (v.state (min 0 n))
    rw [Nat.zero_min]
    exact v.origin
  step i := by
    change Pair.tick B (if i < n then v.offer i else ⟨0,fresh .idle⟩)
      (v.state (min i n)) = some (v.state (min (i+1) n))
    by_cases lt : i < n
    · rw [ite_eq_left lt,Nat.min_eq_left (Nat.le_of_lt lt),
        Nat.min_eq_left (show i+1 ≤ n by omega)]
      exact v.step i
    rw [ite_eq_right lt,Nat.min_eq_right (Nat.le_of_not_gt lt),
      Nat.min_eq_right (show n ≤ i+1 by omega)]
    apply congrArg some
    funext c
    exact Option.some.inj (Q1.Progress.idle (B.slice c) (v.state n c)
      ((Choice.mk 0 (fresh .idle)).atChannel c) (by unfold Choice.atChannel; split <;> rfl))

theorem kept (v : Pair.Trace B) (n : Nat) : Viability.PairedSame v (pause v n) n := by
  refine ⟨?_,fun i lt => (ite_eq_left lt).symm⟩
  change v.state 0 = v.state (min 0 n)
  rw [Nat.zero_min]

theorem paused (cold : v.state 0 = Pair.initial B) (n : Nat) :
    (pause v n).Fair ↔ v.Finished n := by
  constructor
  · intro fair
    obtain ⟨m,done⟩ := (pause v n).both fair
    apply (finish_iff cold n).mp
    intro c
    have fixed := done (max m n) (Nat.le_max_left _ _) c
    change Complete (B.slice c) ((v.state (min (max m n) n) c).cut (B.slice c)) at fixed
    rw [Nat.min_eq_right (Nat.le_max_right _ _)] at fixed
    exact fixed
  intro done
  apply terminalFair (n := n)
  intro c
  rw [Run.cut,← ((kept v n).channel c).state (Nat.le_refl _)]
  exact done.complete c

theorem preserve (p : Provider v n) (same : Viability.PairedSame v z n) : Provider z n :=
  Q1.Progress.Evening.provide (same.1.symm.trans p.cold)
    ((Q1.Progress.Evening.full_iff (same.1.symm.trans p.cold) n).mpr
      ⟨(Q1.Progress.Evening.transfer p.cold same).mp p.accepted,
        Q1.Progress.Evening.transport same p.words⟩)

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

theorem possible_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    (∃ z, Viability.PairedSame v z n ∧ Entrance.ReadyAt u fit z) ↔ Provider v n := by
  constructor
  · rintro ⟨z,same,ready⟩
    have start := same.1.symm.trans cold
    have legal := ((dispatch_iff u fit start).mpr ready).2
    exact preserve ((prefixes_iff start).mp legal n)
      ⟨same.1.symm,fun i lt => (same.2 i lt).symm⟩
  intro p
  have full := (Q1.Progress.Evening.full_iff cold n).mpr ⟨p.accepted,p.words⟩
  obtain ⟨z,same,fair,paths,words⟩ := (Q1.Progress.Evening.full_maximal cold n).mp full
  have start := same.1.symm.trans cold
  have control := (Q1.Progress.Evening.fixed_iff start fair).mpr paths
  exact ⟨z,same,Entrance.scheduled u fit start fair (fun k =>
    Q1.Progress.Evening.provide start ((Q1.Progress.Evening.full_iff start k).mpr
      ⟨Q1.Progress.Evening.before control k,words k⟩))⟩

theorem accepted_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    status v n = .accepted ↔
      ∀ z, Viability.PairedSame v z n → Entrance.ReadyAt u fit z := by
  rw [accept cold n]
  constructor
  · rintro ⟨p,done⟩ z same
    have ready := preserve p same
    apply Entrance.fromPrefix u fit ready
    apply (finish_iff ready.cold n).mp
    intro c
    rw [Run.cut,← (same.channel c).state (Nat.le_refl _)]
    exact done.complete c
  intro all
  have same := kept v n
  exact ⟨(possible_iff u fit cold n).mp ⟨_,same,all _ same⟩,
    (paused cold n).mp ((dispatch_iff u fit (same.1.symm.trans cold)).mpr (all _ same)).1⟩

theorem rejected_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    (∃ i, status v n = .rejected i) ↔
      ∀ z, Viability.PairedSame v z n → ¬ Entrance.ReadyAt u fit z := by
  constructor
  · rintro ⟨i,bad⟩ z same yes
    obtain ⟨lt,_,fault⟩ := (reject cold n i).mp bad
    have p := (possible_iff u fit cold n).mp ⟨z,same,yes⟩
    exact (prefixLegal_iff cold n).mpr p i lt fault
  intro no
  have impossible : ¬ Provider v n := by
    intro p
    obtain ⟨z,same,ready⟩ := (possible_iff u fit cold n).mpr p
    exact no z same ready
  cases h : status v n with
  | accepted => exact False.elim (impossible ((accept cold n).mp h).1)
  | rejected i => exact ⟨i,rfl⟩
  | pending => exact False.elim (impossible ((pending cold n).mp h).1)

theorem pending_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    status v n = .pending ↔
      (∃ z, Viability.PairedSame v z n ∧ Entrance.ReadyAt u fit z) ∧
      ∃ z, Viability.PairedSame v z n ∧ ¬ Entrance.ReadyAt u fit z := by
  constructor
  · intro h
    obtain ⟨p,off⟩ := (pending cold n).mp h
    have same := kept v n
    refine ⟨(possible_iff u fit cold n).mpr p,_,same,?_⟩
    intro yes
    exact off ((paused cold n).mp
      ((dispatch_iff u fit (same.1.symm.trans cold)).mpr yes).1)
  rintro ⟨possible,z,same,no⟩
  have p := (possible_iff u fit cold n).mp possible
  exact (pending cold n).mpr
    ⟨p,fun done => no ((accepted_iff u fit cold n).mp ((accept cold n).mpr ⟨p,done⟩) z same)⟩

/-- Exact timing, including the last inconclusive observation. -/
theorem success (cold : v.state 0 = Pair.initial B) :
    Entrance.ReadyAt u fit v ↔
      ∃ m, First v m ∧ ∀ n, status v n = if m ≤ n then .accepted else .pending := by
  constructor
  · intro h
    obtain ⟨fair,legal⟩ := (dispatch_iff u fit cold).mpr h
    obtain ⟨_,done⟩ := v.actualFinish cold fair
    obtain ⟨m,first⟩ := earliest done
    refine ⟨m,first,?_⟩
    intro n
    have p := (prefixes_iff cold).mp legal n
    by_cases le : m ≤ n
    · rw [ite_eq_left le]
      exact (accept cold n).mpr ⟨p,(first.iff cold n).mp le⟩
    rw [ite_eq_right le]
    exact (pending cold n).mpr ⟨p,fun finish => le (first.2 n finish)⟩
  rintro ⟨m,_,all⟩
  have yes := all m
  rw [ite_eq_left (Nat.le_refl _)] at yes
  exact (accepted_iff u fit cold m).mp yes v ⟨rfl,fun _ _ => rfl⟩

theorem failure (cold : v.state 0 = Pair.initial B) :
    ReadFailure v ↔
      ∃ i, Fault v i ∧ ∀ n, status v n = if i < n then .rejected i else .pending := by
  constructor
  · rintro ⟨i,bad,p,_⟩
    refine ⟨i,bad,?_⟩
    intro n
    by_cases late : i < n
    · rw [ite_eq_left late]
      exact (reject cold n i).mpr ⟨late,p,bad⟩
    rw [ite_eq_right late]
    have prev := (prefixLegal_iff cold n).mp (fun j lt =>
      (prefixLegal_iff cold i).mpr p j (Nat.lt_of_lt_of_le lt (Nat.le_of_not_gt late)))
    exact (pending cold n).mpr
      ⟨prev,fun done => noRetained cold bad (z := v) ⟨rfl,fun _ _ => rfl⟩ ⟨n,done,prev⟩⟩
  rintro ⟨i,bad,_⟩
  exact (failure_iff cold).mp (fun ok => ok i bad)

theorem timeout (cold : v.state 0 = Pair.initial B) :
    (ReadsLegal v ∧ ¬ v.Fair) ↔ ∀ n, status v n = .pending := by
  constructor
  · rintro ⟨legal,unfair⟩ n
    exact (pending cold n).mpr
      ⟨(prefixes_iff cold).mp legal n,fun done => unfair (terminalFair done.complete)⟩
  intro only
  refine ⟨(prefixes_iff cold).mpr (fun n => ((pending cold n).mp (only n)).1),?_⟩
  intro fair
  obtain ⟨n,done⟩ := v.actualFinish cold fair
  exact ((pending cold n).mp (only n)).2 done

theorem trichotomy (cold : v.state 0 = Pair.initial B) :
    (Entrance.ReadyAt u fit v ∧
      ∃ m, First v m ∧ ∀ n, status v n = if m ≤ n then .accepted else .pending) ∨
    (ReadFailure v ∧
      ∃ i, Fault v i ∧ ∀ n, status v n = if i < n then .rejected i else .pending) ∨
    ((ReadsLegal v ∧ ¬ v.Fair) ∧ ∀ n, status v n = .pending) := by
  by_cases legal : ReadsLegal v
  · by_cases fair : v.Fair
    · have ready := (dispatch_iff u fit cold).mp ⟨fair,legal⟩
      exact .inl ⟨ready,(success u fit cold).mp ready⟩
    exact .inr (.inr ⟨⟨legal,fair⟩,(timeout cold).mp ⟨legal,fair⟩⟩)
  have illegal := (failure_iff cold).mp legal
  exact .inr (.inl ⟨illegal,(failure cold).mp illegal⟩)

#assert_proof_axioms resume
#assert_proof_axioms complete_iff
#assert_proof_axioms finish_iff
#assert_proof_axioms accept
#assert_proof_axioms reject
#assert_proof_axioms pending
#assert_proof_axioms kept
#assert_proof_axioms paused
#assert_proof_axioms preserve
#assert_proof_axioms possible_iff
#assert_proof_axioms accepted_iff
#assert_proof_axioms rejected_iff
#assert_proof_axioms pending_iff
#assert_proof_axioms success
#assert_proof_axioms failure
#assert_proof_axioms timeout
#assert_proof_axioms trichotomy
#print axioms accepted_iff
#print axioms rejected_iff
#print axioms pending_iff
#print axioms trichotomy
end Q1.Progress.Output.Dispatch.Late.Timeout
