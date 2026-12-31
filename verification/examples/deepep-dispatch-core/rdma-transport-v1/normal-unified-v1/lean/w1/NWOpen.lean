import LWStableRead

/-! Open control and logical records. The permissive machine admits
every raw tape. Its strict submachine checks Fault after each transition.
Neither reachability notion mentions a continuation. A fresh control
step alone does not certify the strict vote test. For the latter we
move a legal step forward across local stuttering and recheck its guard. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open Q1.Progress.Evening (Provider)
open PrefixData
open _root_.W2.Stream (Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 8200000

variable {B : Launch} {v w z : Pair.Trace B} {n i : Nat} {c : D}

def Unfinished (v : Pair.Trace B) (n : Nat) (c : D) :=
  ¬ Complete (B.slice c) ((v.channel c).cut n)

def Move (v z : Pair.Trace B) (n : Nat) (c : D) :=
  Viability.PairedSame v z n ∧ (z.offer n).channel = c ∧
  Pair.tick B (z.offer n) (v.state n) = some (z.state (n+1)) ∧
  z.state (n+1) c ≠ v.state n c ∧
  ∀ d, d ≠ c → z.state (n+1) d = v.state n d

theorem putNext (cold : v.state 0 = Pair.initial B) (n : Nat) (a : Choice) :
    ∃ z, Viability.PairedSame v z n ∧ z.offer n = a := by
  let z := play B (fun j => if j < n then v.offer j else a)
  refine ⟨z,⟨cold,fun j lt => (ite_eq_left lt).symm⟩,?_⟩
  exact ite_eq_right (Nat.lt_irrefl n)

theorem moved (same : Viability.PairedSame v z n) (selected : (z.offer n).channel = c)
    (diff : z.state (n+1) c ≠ v.state n c) : Move v z n c := by
  have atN := same.retained.states n (Nat.le_refl n)
  have step := z.step n
  rw [atN] at step
  exact ⟨same,selected,step,diff,fun d ne =>
    Pair.isolated step d (fun eq => ne (eq.symm.trans selected))⟩

/-- Includes raw histories already rejected by the strict monitor.
One actual paired tick changes the selected world's state. -/
theorem freshStep (cold : v.state 0 = Pair.initial B) (off : Unfinished v n c) :
    ∃ z, Move v z n c ∧ ∃ k, (z.offer n).offer = fresh k := by
  obtain ⟨k,y,step,ne⟩ := executable ((v.channel c).reached n) off
  obtain ⟨z,same,eq⟩ := putNext cold n ⟨c,fresh k⟩
  have paired := z.step n
  rw [eq,same.retained.states n (Nat.le_refl _)] at paired
  have fired := Pair.projectStep paired c
  rw [Choice.atChannel,ite_eq_left (show (Choice.mk c (fresh k)).channel = c from rfl)] at fired
  have sameY : z.state (n+1) c = y := Option.some.inj (fired.symm.trans step)
  exact ⟨z,moved same (congrArg Choice.channel eq)
    (fun h => ne (h.symm.trans sameY)),k,congrArg Choice.offer eq⟩

/-- The new choice at n is the old choice at i. Only the target world
needs to agree at these two times. A jumped value still witnesses a
jump at exactly the earlier raw edge j. A split still has the same
pre- and post-scanner. No claim is made about an arbitrary reordering. -/
theorem pullFault (same : Viability.PairedSame z w n) (le : n ≤ i)
    (offer : z.offer n = w.offer i) (chosen : (w.offer i).channel = c)
    (pre : z.state n c = w.state i c) (post : z.state (n+1) c = w.state (i+1) c) :
    Fault z n → Fault w i := by
  rintro (⟨d,word,l,x,j,g⟩ | ⟨d,b,vote⟩)
  · have eq : d = c := g.1.1.symm.trans ((congrArg Choice.channel offer).trans chosen)
    subst d
    obtain ⟨ask,lt,here,low,high⟩ := g
    have trial : Proposed w i c word l x := by
      unfold Proposed at ask
      rw [offer,pre] at ask
      exact ask
    have value : clipped z n c word x = clipped w i c word x := by
      unfold clipped
      change Q1.Progress.Evening.Interval.clip (word.value ((z.state n c).cut (B.slice c)))
        (Q1.Progress.Evening.Interval.floorAt (z.state n c) (z.offer n).offer.site word) (some x) = _
      rw [offer,pre] <;> rfl
    rw [value,Run.cut,(same.channel c).state (Nat.le_of_lt lt)] at low
    rw [value,Run.cut,(same.channel c).state (show j+1 ≤ n from lt)] at high
    exact .inl ⟨c,word,l,x,j,trial,Nat.lt_of_lt_of_le lt le,
      (congrArg Choice.channel (same.2 j lt)).symm.trans here,low,high⟩
  have eq : d = c := vote.1.symm.trans ((congrArg Choice.channel offer).trans chosen)
  subst d
  unfold LastVote at vote
  rw [offer,pre,post] at vote
  exact .inr ⟨c,b,vote⟩

/-- A successful control continuation is derived from the finite read
and vote checks. Its first completion m is shared by all demands. -/
theorem progressExtension (h : Provider v n) :
    ∃ w m, Viability.PairedSame v w n ∧ ProgressTo w m := by
  have full := (Q1.Progress.Evening.full_iff h.cold n).mpr ⟨h.accepted,h.words⟩
  obtain ⟨w,kept,k,tail⟩ := Q1.Progress.Evening.nextDelivery h.cold full
  have actual := (tail k (Nat.le_refl k)).2
  have start := kept.contract.cold
  have legal := ((terminal_iff start).mpr ⟨k,actual.done,actual.provider⟩).2
  obtain ⟨m,first⟩ := earliest actual.done
  exact ⟨w,m,kept.kept.same,progressTo start kept.fair legal first⟩

theorem strictStep (h : Provider v n) (off : Unfinished v n c) :
    ∃ z, Move v z n c ∧ Provider z (n+1) := by
  obtain ⟨w,m,same,control⟩ := progressExtension h
  have off' : Unfinished w n c := by
    unfold Unfinished
    rw [Run.cut,← (same.channel c).state (Nat.le_refl n)]
    exact off
  have lt : n < m := by
    apply Nat.lt_of_not_ge
    intro le
    exact off' ((Native.persists w (control.readings 0).cold control.first.1 le).complete c)
  have ne : w.state m c ≠ w.state n c := by
    intro eq
    have done : Complete (B.slice c) ((w.state m c).cut (B.slice c)) :=
      control.first.1.complete c
    rw [eq] at done
    exact off' done
  obtain ⟨i,le,_,still,changed⟩ :=
    Native.boundary (f := fun j => w.state j c) (Nat.le_of_lt lt) ne
  have chosen : (w.offer i).channel = c := Classical.byContradiction
    (fun away => changed (Pair.isolated (w.step i) c away))
  obtain ⟨z,kept,eq⟩ := putNext h.cold n (w.offer i)
  have prev : Viability.PairedSame z w n :=
    ⟨kept.1.symm.trans same.1,fun j hj => (kept.2 j hj).symm.trans (same.2 j hj)⟩
  have pre : z.state n c = w.state i c :=
    (congrFun (prev.retained.states n (Nat.le_refl _)).symm c).trans
      (still i le (Nat.le_refl _)).symm
  have post : z.state (n+1) c = w.state (i+1) c := by
    have step := Pair.projectStep (z.step n) c
    rw [eq,pre] at step
    exact Option.some.inj (step.symm.trans (Pair.projectStep (w.step i) c))
  have movedNow : z.state (n+1) c ≠ v.state n c := by
    intro unchanged
    exact changed (post.symm.trans (unchanged.trans
      ((congrFun (kept.retained.states n (Nat.le_refl _)).symm c).trans pre)))
  refine ⟨z,moved kept ((congrArg Choice.channel eq).trans chosen) movedNow,?_⟩
  have prior := Timeout.preserve h kept
  apply (prefixLegal_iff prior.cold _).mp
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | early
  · exact fun fault => (prefixLegal_iff (control.readings (i+1)).cold _).mpr
      (control.readings (i+1)) i (Nat.lt_succ_self _) (pullFault prev le eq chosen pre post fault)
  exact (prefixLegal_iff prior.cold n).mpr prior j early

/-- One and the same continuation takes the immediate legal move, then
makes a strict effective change in this channel before first finish.
The move and the effective change are allowed to coincide. -/
def Escape (v : Pair.Trace B) (n : Nat) (c : D) :=
  ∃ w m i, Move v w n c ∧ ProgressTo w m ∧
    FirstChange (w.channel c).cut n i ∧ i < m ∧ Native.Joint.Advance w c i

theorem escape (h : Provider v n) (off : Unfinished v n c) : Escape v n c := by
  obtain ⟨z,move,ok⟩ := strictStep h off
  obtain ⟨w,m,keep,progress⟩ := progressExtension ok
  obtain ⟨same,selected,_,ne,_⟩ := move
  have retained : Viability.PairedSame v w n :=
    ⟨same.1.trans keep.1,fun j hj => (same.2 j hj).trans
      (keep.2 j (Nat.lt_succ_of_lt hj))⟩
  have start : Unfinished w n c := by
    unfold Unfinished
    rw [Run.cut,← (retained.channel c).state (Nat.le_refl _)]
    exact off
  obtain ⟨i,change,lt,advance,_⟩ := progress.change c n start
  refine ⟨w,m,i,moved retained ?_ ?_,progress,change,lt,advance⟩
  · rw [← keep.2 n (Nat.lt_succ_self _)]
    exact selected
  rw [keep.retained.states (n+1) (Nat.le_refl _)]
  exact ne

structure OpenRun (u : DLayout.SharedInput B) (v : Pair.Trace B)
    (cold : v.state 0 = Pair.initial B) : Prop where
  control : ∀ n, Native.Joint.AtTime v n
  rows : ∀ d r n, Prefix v d r n
  logical : ∀ p : Posting v, Logical u cold p
  labels : PrefixData.Records u cold
  reads : StableReads u cold
  unfinished : ∀ n, ¬ v.Finished n ↔ ∃ c, Unfinished v n c
  raw : ∀ n c, Unfinished v n c → ∃ z, Move v z n c ∧ ∃ k, (z.offer n).offer = fresh k
  strict : ∀ n c, Provider v n → Unfinished v n c → Escape v n c
  extend : ∀ n, Provider v n ↔ ∃ w m, Viability.PairedSame v w n ∧ ProgressTo w m
  actual : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔
    ∃ m, ProgressTo v m ∧ ∀ k, ProgressTo v k → k = m

theorem openRun (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) :
    OpenRun u v cold := by
  refine ⟨Native.Joint.safeAt v cold,prefixSafe cold,PrefixData.logical u cold,
    PrefixData.records u cold,stableReads u cold,?_,fun _ _ => freshStep cold,
    fun _ _ => escape,?_,progression_iff cold⟩
  · intro k
    constructor
    · intro no
      apply Classical.byContradiction
      intro deny
      exact no ((Timeout.finish_iff cold k).mp
        (fun d => Classical.byContradiction (fun bad => deny ⟨d,bad⟩)))
    rintro ⟨d,bad⟩ done
    exact bad (done.complete d)
  intro k
  refine ⟨progressExtension,?_⟩
  rintro ⟨y,_,same,p⟩
  exact Timeout.preserve (p.readings k)
    ⟨same.1.symm,fun j hj => (same.2 j hj).symm⟩

#assert_proof_axioms putNext
#assert_proof_axioms moved
#assert_proof_axioms freshStep
#assert_proof_axioms pullFault
#assert_proof_axioms progressExtension
#assert_proof_axioms strictStep
#assert_proof_axioms escape
#assert_proof_axioms openRun
#print axioms openRun
end Q1.Progress.Output.Dispatch.Late.Night
