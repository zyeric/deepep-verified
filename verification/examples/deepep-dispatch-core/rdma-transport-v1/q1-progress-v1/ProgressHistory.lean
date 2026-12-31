import ProgressJournal

namespace Q1.Progress.Run
open N9.ForwarderBatch (Event State Frame Step Phase reached_invariant actual_batch_store
  latest_report_matches_state latest_report_occurrence retirement_cut)

variable {a : Input} (u : Run a) {d : D} {r : R} {i n : Nat} {e : Event}

theorem emitted (h : u.event d r i = some e) :
    Step (a.cfg d r) (u.owner d r i) e (u.owner d r (i+1)) := by
  have recd := u.records d r i
  rw [h] at recd
  exact recd.1

theorem ignored (h : u.event d r i = none) : u.owner d r (i+1) = u.owner d r i := by
  have recd := u.records d r i
  rw [h] at recd
  exact recd

theorem reportIsLast (init : u.state 0 = World.initial a) (d r n s) :
    N9.ForwarderBatch.latestBatchReport (u.journal d r n) ((a.cfg d r).owner.report s) =
      if ((u.cut n).port d r).report s = 0 then none else some (((u.cut n).port d r).report s) :=
  (latest_report_matches_state (u.fromInitial init d r n).1 s).trans
    ((reached_invariant ((u.sound n).endp d r).reached).stores s)

theorem written (init : u.state 0 = World.initial a) (d r n s)
    (pos : ((u.cut n).port d r).report s ≠ 0) :
    ∃ i, i < n ∧ u.event d r i =
      some (.batchStore ((a.cfg d r).owner.report s) (((u.cut n).port d r).report s)) := by
  have last := u.reportIsLast init d r n s
  rw [ite_eq_right pos] at last
  obtain ⟨before,f,after,logs,stored,_⟩ := latest_report_occurrence last
  have mem : f ∈ u.journal d r n := by simp [logs]
  obtain ⟨i,hi,event,_⟩ := (u.occurrence d r n _).mp mem
  exact ⟨i,hi,by rw [event,stored]⟩

theorem stopped (init : u.state 0 = World.initial a) (d r)
    (retired : ((u.cut n).port d r).retired = true) :
    ∃ i, i < n ∧ u.event d r i = some (.retire (a.cfg d r).owner) ∧
      ∀ j, i < j → u.event d r j = none := by
  have phase := (reached_invariant ((u.sound n).endp d r).reached).retired.mp retired
  obtain ⟨_,before,_,_,logs,_⟩ :=
    retirement_cut (u.fromInitial init d r n).1 (a.formed d r) phase
  have mem : (⟨before,.retire (a.cfg d r).owner,u.owner d r n⟩ : Frame) ∈ u.journal d r n :=
    by simp [logs]
  obtain ⟨i,hi,event,_⟩ := (u.occurrence d r n _).mp mem
  refine ⟨i,hi,event,?_⟩
  have edge := u.emitted event
  have flag : ((u.cut (i+1)).port d r).retired = true :=
    (reached_invariant ((u.sound (i+1)).endp d r).reached).retired.mpr
      ((N9.ForwarderBatch.step_retires_iff edge).mpr rfl)
  intro j hj
  have ended : (u.owner d r j).retiredBit = true :=
    ((u.grows (Nat.succ_le_of_lt hj)).port d r).retired flag
  cases hit : u.event d r j with
  | none => rfl
  | some e =>
    have live := ((u.logged d r j).mp (by rw [hit]; rfl)).2
    exact (Bool.false_ne_true (live.symm.trans ended)).elim

def Announcement (d : D) (r : R) (i k : Nat) :=
  i < k ∧ (∀ j, i < j → j < k → u.event d r j = none) ∧
  u.event d r k = some (.publishNvl (u.owner d r (i+1)).nvlTail) ∧
  ((u.cut (k+1)).port d r).tail = (u.owner d r (i+1)).nvlTail ∧
  ((u.cut (k+1)).port d r).postedInputs = ((u.cut (k+1)).port d r).seen

/-- The next local event really is the matching NVL release. Unrelated
attempts can occupy arbitrarily many intervening global indices. -/
theorem announced (pending : (u.owner d r (i+1)).phase = .publish)
    (early : i < n) (retired : ((u.cut n).port d r).retired = true) :
    ∃ k, k < n ∧ u.Announcement d r i k := by
  have search (j) (hj : i+1 ≤ j) :
      (u.owner d r j = u.owner d r (i+1) ∧ ∀ t, i < t → t < j → u.event d r t = none) ∨
      ∃ k, k < j ∧ u.Announcement d r i k := by
    induction hj with
    | refl => exact .inl ⟨rfl,by intros; omega⟩
    | @step j le ih =>
      rcases ih with ⟨eq,prior⟩ | ⟨k,lt,hit⟩
      · cases ev : u.event d r j with
        | none =>
          refine .inl ⟨(u.ignored ev).trans eq,?_⟩
          intro t lo hi
          by_cases same : t = j
          · exact same.symm ▸ ev
          · exact prior t lo (by omega)
        | some e =>
          have phase := (congrArg State.phase eq).trans pending
          have step := u.emitted ev
          have pub (x y : State) (e : Event) (here : x.phase = .publish)
              (edge : Step (a.cfg d r) x e y) :
              e = .publishNvl x.nvlTail ∧ y.nvlPublished = x.nvlTail ∧ y.phase = .outer := by
            cases edge <;> simp_all
          obtain ⟨label,tail,reset⟩ := pub _ _ _ phase step
          have endp := (u.sound (j+1)).endp d r
          have no : ¬ ((u.cut (j+1)).port d r).postedInputs <
              ((u.cut (j+1)).port d r).seen := by
            intro behind
            have bad := reset.symm.trans (endp.pending.mpr behind)
            contradiction
          refine .inr ⟨j,Nat.lt_succ_self _,le,prior,?_,?_,?_⟩
          · rw [ev,label,eq]
          · exact endp.equal.trans (tail.trans (congrArg State.nvlTail eq))
          · exact Nat.le_antisymm endp.posted (Nat.le_of_not_gt no)
      · exact .inr ⟨k,by omega,hit⟩
  rcases search n early with ⟨eq,_⟩ | found
  · have stop : (u.owner d r n).phase = .retired :=
      (reached_invariant ((u.sound n).endp d r).reached).retired.mp retired
    rw [eq,pending] at stop
    contradiction
  · exact found

def Stores (d : D) (r : R) (s : S) (i count : Nat) :=
  u.event d r i = some (.batchStore ((a.cfg d r).owner.report s) count)

theorem storeProperties (s count) (written : u.Stores d r s i count) :
    ((u.cut i).port d r).report s < count ∧ count ≤ a.total d s ∧
      ((u.cut (i+1)).port d r).report s = count ∧
      ((u.cut (i+1)).port d r).postedInputs < ((u.cut (i+1)).port d r).seen := by
  obtain ⟨lt,_,hi,now,_,phase⟩ := actual_batch_store ((u.sound i).endp d r).reached
    (u.emitted written) s count (by simp [Event.reportAt])
  exact ⟨lt,Nat.le_trans hi (Nat.le_of_eq (a.size d r s)),now,((u.sound (i+1)).endp d r).pending.mp phase⟩

/-- A zero column has no batch store. For each nonempty column, the
last store strictly precedes its release and that reader's retirement. -/
def Account (d : D) (r : R) (n : Nat) :=
  ∃ t, t < n ∧ u.event d r t = some (.retire (a.cfg d r).owner) ∧
    (∀ j, t < j → u.event d r j = none) ∧
    ∀ s, if a.total d s = 0 then ∀ i m, ¬ u.Stores d r s i m
      else ∃ i k, k < t ∧ u.Stores d r s i (a.total d s) ∧
        ((u.cut (i+1)).port d r).postedInputs < ((u.cut (i+1)).port d r).seen ∧
        u.Announcement d r i k ∧ ∀ j, i < j → ∀ m, ¬ u.Stores d r s j m

theorem account (init : u.state 0 = World.initial a) (d r)
    (retired : ((u.cut n).port d r).retired = true) : u.Account d r n := by
  obtain ⟨t,ht,label,off⟩ := u.stopped init d r retired
  refine ⟨t,ht,label,off,?_⟩
  intro s
  split
  · rename_i zero
    intro j m store
    have := u.storeProperties s m store
    omega
  · rename_i pos
    have full := (((u.valid n).owners d r).ended retired).2.2 s
    obtain ⟨j,hj,store⟩ := u.written init d r n s (full.symm ▸ pos)
    rw [full] at store
    obtain ⟨_,_,last,gap⟩ := u.storeProperties s _ store
    obtain ⟨k,_,pub⟩ := u.announced (((u.sound (j+1)).endp d r).pending.mpr gap) hj retired
    have early : k < t := by
      have action := pub.2.2.1
      by_cases same : k = t
      · simp [same,label] at action
      · apply Nat.lt_of_not_ge
        intro later
        rw [off k (by omega)] at action
        contradiction
    refine ⟨j,k,early,store,gap,pub,?_⟩
    intro l late m next
    have mono := ((u.grows (show j+1 ≤ l from late)).port d r).report s
    rw [last] at mono
    obtain ⟨lt,hi,_⟩ := u.storeProperties s m next
    exact Nat.not_lt_of_ge (Nat.le_trans hi mono) lt

theorem actualFinish (init : u.state 0 = World.initial a) (fair : u.Fair) :
    ∃ n, Complete a (u.cut n) ∧ (∀ d r, u.Account d r n) ∧
      CommVerify.replay (World.tick a) ((List.range n).map u.offer) (World.initial a) =
        some (u.state n) ∧ ∀ j, n ≤ j → u.state j = u.state n := by
  obtain ⟨n,done,endState⟩ := fair.terminal
  exact ⟨n,done,fun d r => u.account init d r (done.retired d r),init ▸ u.path n,endState⟩

#assert_proof_axioms actualFinish
#assert_proof_axioms written
#assert_proof_axioms stopped
#assert_proof_axioms announced
end Q1.Progress.Run
