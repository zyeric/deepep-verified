import BEffect

/-! A column that is not settled must itself advance at some finite
effective step. No assertion that all effective steps are column events. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {i j n : Nat} {B : Launch} {v : Pair.Trace B} {c : D}

structure Settled (total : Nat) (p : Shared) : Prop where
  links : p.wire.ready = total ∧ p.wire.sent = total ∧ p.wire.published = total ∧
    p.wire.applied = p.wire.issued ∧ total ≤ p.wire.applied+4
  retired : ∀ r, p.retired r = true
  reported : ∀ r, p.report r = total
  exited : p.exited = true

def Rest (a : Input) (x : Cut) :=
  (∀ s, x.joined s = true) ∧ (∀ d r, (x.port d r).postedInputs = (x.port d r).seen) ∧
    ∀ d r, (x.port d r).tail = a.rows d r ∧ (x.port d r).done = a.rows d r ∧
      (x.port d r).head = a.rows d r

theorem full {x : Cut} (done : Complete a x) (d s) :
    Settled (a.total d s) (observable x d s) :=
  ⟨done.links d s,done.retired d,fun r => done.reports d r s,done.exited d⟩

theorem separate {x : Cut} : Complete a x ↔
    (∀ d s, Settled (a.total d s) (observable x d s)) ∧ Rest a x := by
  constructor
  · exact fun done => ⟨full done,done.joined,done.posted,done.windows⟩
  · rintro ⟨cols,joined,posted,drained⟩
    exact ⟨joined,fun d s => (cols d s).links,fun d r s => (cols d s).reported r,posted,
      fun d => (cols d 0).retired,fun d => (cols d 0).exited,drained⟩

def commonAt (v : Pair.Trace B) (c d : D) (s : S) (n : Nat) :=
  common (CreditBridge.column (B.slice c) (v.state n c) c d s)

theorem sameShared (v : Pair.Trace B) (c d : D) (s : S) (n : Nat) :
    commonAt v c d s n = observable ((v.channel c).cut n) d s := rfl

theorem sharedChange (v : Pair.Trace B) (fair : v.Fair) (c d : D) (s : S) (n : Nat)
    (off : ¬ Settled ((B.slice c).total d s) (commonAt v c d s n)) :
    ∃ i, n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → commonAt v c d s j = commonAt v c d s n) ∧
      commonAt v c d s (i+1) ≠ commonAt v c d s i ∧ Effective v c i ∧ Chosen v c i := by
  obtain ⟨m,after⟩ := (fair c).terminates
  have done : Settled ((B.slice c).total d s) (commonAt v c d s (max n m)) :=
    full (after (max n m) (Nat.le_max_right _ _)) d s
  have diff : commonAt v c d s (max n m) ≠ commonAt v c d s n :=
    fun eq => off (eq ▸ done)
  obtain ⟨i,le,_,same,changed⟩ := boundary (Nat.le_max_left _ _) diff
  have sel : (v.offer i).channel = c := by
    apply Classical.byContradiction
    intro other
    exact changed (congrArg (fun x => common (CreditBridge.column (B.slice c) x c d s))
      (Pair.isolated (v.step i) c other))
  have eff : Effective v c i := ⟨sel,(v.channel c).mono i,
    fun eq => changed (congrArg (fun x => observable x d s) eq),
    fun e ne => Pair.isolated (v.step i) e (fun h => ne (h.symm.trans sel))⟩
  exact ⟨i,le,same,changed,eff,engaged eff⟩

theorem alreadyExited (u : Run a) (n) (d)
    (stop : ((u.state n).scan d).exited = true) :
    (u.state (n+1)).scan d = (u.state n).scan d := by
  rw [(frame (u.reached n) (u.step n)).board]
  split
  · simp only [Scanner.tick,stop,ite_true]
  · rfl

theorem stays {n : Nat} (h : Settled (a.total d s) (observable (u.cut n) d s)) :
    observable (u.cut (n+1)) d s = observable (u.cut n) d s := by
  have retired (r) := ((u.mono n).port d r).retired (h.retired r)
  have exited := (u.mono n).exited d h.exited
  have report (r) : ((u.cut (n+1)).port d r).report s = ((u.cut n).port d r).report s :=
    (((u.valid (n+1)).owners d r).ended (retired r)).2.2 s |>.trans (h.reported r).symm
  have wire : (u.cut (n+1)).link d s = (u.cut n).link d s := by
    have same : ((u.cut (n+1)).link d s).issued = ((u.cut n).link d s).issued :=
      congrArg (fun x : Scanner => x.issued s) (alreadyExited u n d h.exited)
    have growing := (u.mono n).link d s
    have upper := (u.valid (n+1)).links d s
    obtain ⟨r,t,p,f,_⟩ := h.links
    simp only [observable] at r t p f
    have bound := upper.readyBound
    have link := upper.submitted
    have post := upper.visible
    have approved := upper.landed
    obtain ⟨l1,l2,l3,_,l4⟩ := growing
    generalize (u.cut (n+1)).link d s = y, (u.cut n).link d s = x at *
    cases x; cases y
    simp only [Link.mk.injEq] at *
    omega
  unfold observable
  rw [wire]
  have eqReport : (fun r => ((u.cut (n+1)).port d r).report s) =
      (fun r => ((u.cut n).port d r).report s) := funext report
  have eqRetired : (fun r => ((u.cut (n+1)).port d r).retired) =
      (fun r => ((u.cut n).port d r).retired) := funext fun r =>
    (retired r).trans (h.retired r).symm
  rw [eqReport,eqRetired,exited]
  exact congrArg (fun b => Shared.mk _ _ _ b) h.exited.symm

#assert_proof_axioms full
#assert_proof_axioms separate
#assert_proof_axioms sharedChange
#assert_proof_axioms alreadyExited
#assert_proof_axioms stays
end Q1.Progress.Native.Joint
