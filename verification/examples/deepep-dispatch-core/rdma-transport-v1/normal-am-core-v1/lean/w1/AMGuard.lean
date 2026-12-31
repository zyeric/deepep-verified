import AMFair
import NWUnified

/-! The control gate can ask for history only on a strictly positive
stale effective sample. Two changes on that channel bound the unique
plateau with the observed value. This is a fact about counters, not
the identity of a store. The final vote guard is independent. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open Q1.Progress.Evening (Provider Origin monotone)
set_option maxRecDepth 65536
set_option maxHeartbeats 9600000

variable {B : Launch} {v z : Pair.Trace B} {i n b e x y : Nat} {c d : D} {r : R}
  {w : Word} {l : L}

def Middle (v : Pair.Trace B) (i : Nat) (c : D) (w : Word) (l : L) (x : Nat) :=
  Proposed v i c w l x ∧ 0 < clipped v i c w x ∧
    clipped v i c w x < w.value ((v.channel c).cut i)

/-- The only counter observations used here are at the endpoints of
two raw transitions. All four cuts precede or equal the read cut. -/
structure Span (v : Pair.Trace B) (c : D) (w : Word) (y b e : Nat) : Prop where
  lt : b < e
  left : (v.offer b).channel = c
  right : (v.offer e).channel = c
  below : w.value ((v.channel c).cut b) < y
  start : w.value ((v.channel c).cut (b+1)) = y
  stop : w.value ((v.channel c).cut e) = y
  above : y < w.value ((v.channel c).cut (e+1))

theorem Span.coverage (h : Span v c w y b e) (j : Nat) :
    w.value ((v.channel c).cut j) = y ↔ b < j ∧ j ≤ e := by
  constructor
  · intro eq
    exact ⟨Nat.lt_of_not_ge fun le => Nat.ne_of_lt (Nat.lt_of_le_of_lt
      (Q1.Progress.Evening.monotone (v.channel c) w le) h.below) eq,
      Nat.le_of_not_gt fun lt => Nat.ne_of_lt (Nat.lt_of_lt_of_le h.above
        (Q1.Progress.Evening.monotone (v.channel c) w (Nat.succ_le_of_lt lt))) eq.symm⟩
  rintro ⟨lo,hi⟩
  exact Nat.le_antisymm
    (Nat.le_trans (Q1.Progress.Evening.monotone (v.channel c) w hi) (Nat.le_of_eq h.stop))
    (Nat.le_trans (Nat.le_of_eq h.start.symm) (Q1.Progress.Evening.monotone (v.channel c) w (Nat.succ_le_of_lt lo)))

theorem Span.unique {b' e' : Nat} (h : Span v c w y b e) (h' : Span v c w y b' e') :
    b = b' ∧ e = e' := by
  have left := (h.coverage _).mp h'.start
  have right := (h'.coverage _).mp h.start
  exact ⟨Nat.le_antisymm (Nat.le_of_lt_succ left.1) (Nat.le_of_lt_succ right.1),
    Nat.le_antisymm ((h'.coverage _).mp h.stop).2 ((h.coverage _).mp h'.stop).2⟩

theorem noRetired (p : Middle v i c (.retired d r) l x) : False := by
  have bit : (Word.retired d r).value ((v.channel c).cut i) ≤ 1 := by
    simp only [Word.value]
    cases (((v.channel c).cut i).port d r).retired <;> decide
  exact Nat.not_lt_of_ge (Nat.le_trans bit p.2.1) p.2.2

theorem spanOfMiddle (cold : v.state 0 = Pair.initial B)
    (p : Middle v i c w l x) (ok : Origin (v.channel c) i w l) :
    ∃ b e, e < i ∧ Span v c w (clipped v i c w x) b e := by
  obtain ⟨j,birth⟩ := ok.birth
  cases j with
  | zero =>
    have eq := birth.value.trans p.1.value
    rw [Run.cut,Native.coldChannel v cold c,Q1.Progress.Evening.Interval.zero] at eq
    exact False.elim (Nat.ne_of_lt p.2.1 eq)
  | succ b =>
    have start := birth.value.trans p.1.value
    have rise := birth.first b (Nat.lt_succ_self b)
    rw [p.1.value] at rise
    have moved : w.value ((v.channel c).cut i) ≠ w.value ((v.channel c).cut (b+1)) :=
      fun eq => Nat.ne_of_lt p.2.2 (start.symm.trans eq.symm)
    obtain ⟨e,le,lt,still,ne⟩ := Native.boundary
      (f := fun j => w.value ((v.channel c).cut j)) birth.earlier moved
    have stop := (still e le (Nat.le_refl _)).trans start
    have high := Nat.lt_of_le_of_ne (Q1.Progress.Evening.monotone (v.channel c) w (Nat.le_succ e)) (Ne.symm ne)
    have pick : (v.offer e).channel = c := by
      apply Classical.byContradiction
      intro away
      exact ne (congrArg (fun z : World => w.value (z.cut (B.slice c)))
        (Pair.isolated (v.step e) c away))
    exact ⟨b,e,lt,le,birth.writer.2.1,pick,rise,start,stop,Nat.lt_of_le_of_lt (Nat.le_of_eq stop.symm) high⟩

theorem requestedLive (p : Proposed v i c w l x) : Unfinished v i c := by
  intro done
  have quiet := Closed.stopped ((v.channel c).sound i) done l ((v.channel c).site i)
  have impossible : none = some w := quiet.symm.trans p.ask
  contradiction

theorem votingLive (p : LastVote v i c d) : Unfinished v i c := by
  intro done
  have old := p.2.2.1
  have next := p.2.2.2.1
  have eq : v.state (i+1) c = v.state i c :=
    (v.channel c).stays (i := i) done _ (Nat.le_succ i)
  rw [eq,old] at next
  contradiction

/-- Only the selected channel is checked. A completed projection can
be omitted even before global termination. Zero and current effective
values require no span, and retired never has an interior integer. -/
def Guard (v : Pair.Trace B) (i : Nat) :=
  ∀ c, (v.offer i).channel = c → (∃ k, Enabled v i c k) →
    (∀ w l x, Middle v i c w l x →
      ∃ b e, e < i ∧ Span v c w (clipped v i c w x) b e) ∧
    (∀ d, ¬ LastVote v i c d)

def Checked (v : Pair.Trace B) (n : Nat) := ∀ i, i < n → Guard v i

theorem guard_iff (cold : v.state 0 = Pair.initial B) (i : Nat) :
    Guard v i ↔ ¬ Fault v i := by
  constructor
  · rintro ok (⟨c,w,l,x,j,h⟩ | ⟨c,d,vote⟩)
    · have p : Middle v i c w l x :=
        ⟨h.1,Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.2.2.1,
          Nat.lt_of_lt_of_le h.2.2.2.2 (Q1.Progress.Evening.monotone (v.channel c) w (Nat.succ_le_of_lt h.2.1))⟩
      have checked := ok c h.1.1 (enabledOfUnfinished (requestedLive h.1))
      obtain ⟨_,e,lt,span⟩ := checked.1 w l x p
      exact (Q1.Progress.Evening.Interval.absent_iff (Native.coldChannel v cold c) i w l).mpr
        ⟨j,h.skipped⟩ ⟨e,Nat.le_of_lt lt,span.stop.trans h.1.value.symm⟩
    exact (ok c vote.1 (enabledOfUnfinished (votingLive vote))).2 d vote
  intro ok c _ _
  refine ⟨?_,fun d vote => ok (.inr ⟨c,d,vote⟩)⟩
  intro w l x p
  exact spanOfMiddle cold p (((legalStep_iff cold i).mp ok c).1 w l p.1.ask)

theorem checked_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    Checked v n ↔ Provider v n := by
  rw [← prefixLegal_iff cold n]
  exact ⟨fun h i lt => (guard_iff cold i).mp (h i lt),
    fun h i lt => (guard_iff cold i).mpr (h i lt)⟩

theorem guards_iff (cold : v.state 0 = Pair.initial B) :
    (∀ i, Guard v i) ↔ ReadsLegal v :=
  forall_congr' (guard_iff cold)

theorem moveUnfinished (step : Move v z n c) : Unfinished v n c := by
  intro done
  have atN := (step.1.channel c).state (Nat.le_refl n)
  have complete : Complete (B.slice c) ((z.channel c).cut n) := by
    rw [Run.cut,← atN]
    exact done
  exact step.2.2.2.1 (((z.channel c).stays (i := n) complete (n+1) (Nat.le_succ _)).trans atN.symm)

/-- The one-step witness itself is sufficient. Neither a separately
supplied fair suffix nor progress of the observed choices is needed. -/
theorem immediate_iff (cold : v.state 0 = Pair.initial B) (n : Nat) (c : D) :
    Checked v n ∧ Unfinished v n c ↔ ∃ z, Move v z n c ∧ Checked z (n+1) := by
  constructor
  · rintro ⟨check,off⟩
    obtain ⟨z,step,ok⟩ := strictStep ((checked_iff cold n).mp check) off
    exact ⟨z,step,(checked_iff ok.cold _).mpr ok⟩
  rintro ⟨z,step,check⟩
  have init := step.1.1.symm.trans cold
  have earlier := (checked_iff init n).mp (fun i lt => check i (Nat.lt_succ_of_lt lt))
  exact ⟨(checked_iff cold n).mpr (Timeout.preserve earlier
    ⟨step.1.1.symm,fun _ lt => (step.1.2 _ lt).symm⟩),moveUnfinished step⟩

theorem escape_iff (cold : v.state 0 = Pair.initial B) (n : Nat) (c : D) :
    Checked v n ∧ Unfinished v n c ↔ Escape v n c := by
  constructor
  · exact fun h => escape ((checked_iff cold n).mp h.1) h.2
  rintro ⟨z,_,_,step,prog,_⟩
  exact (immediate_iff cold n c).mpr
    ⟨z,step,(checked_iff (prog.readings (n+1)).cold _).mpr (prog.readings (n+1))⟩

theorem extension_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    Checked v n ↔ ∃ z m, Viability.PairedSame v z n ∧ ProgressTo z m := by
  rw [checked_iff cold n]
  refine ⟨progressExtension,?_⟩
  rintro ⟨_,_,same,p⟩
  exact Timeout.preserve (p.readings n) ⟨same.1.symm,fun _ lt => (same.2 _ lt).symm⟩

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

theorem successAt_iff (cold : v.state 0 = Pair.initial B) (m : Nat) :
    First v m ∧ Checked v m ↔ Success u fit v m := by
  rw [checked_iff cold m]
  exact ((unified u fit cold).earliest m).symm

theorem success_iff (cold : v.state 0 = Pair.initial B) :
    OneReady v ∧ (∀ i, Guard v i) ↔ ∃ m, Success u fit v m := by
  rw [raw_iff cold,guards_iff cold,and_assoc]
  exact criterion u fit cold

#assert_proof_axioms Span.coverage
#assert_proof_axioms Span.unique
#assert_proof_axioms noRetired
#assert_proof_axioms spanOfMiddle
#assert_proof_axioms requestedLive
#assert_proof_axioms votingLive
#assert_proof_axioms guard_iff
#assert_proof_axioms checked_iff
#assert_proof_axioms guards_iff
#assert_proof_axioms moveUnfinished
#assert_proof_axioms immediate_iff
#assert_proof_axioms escape_iff
#assert_proof_axioms extension_iff
#assert_proof_axioms successAt_iff
#assert_proof_axioms success_iff
#print axioms success_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
