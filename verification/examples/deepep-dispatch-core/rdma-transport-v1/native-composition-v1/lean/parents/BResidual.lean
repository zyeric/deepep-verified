import BExplain

/-! The exact two cases for an unfinished channel. When the common
columns are terminal, the entire observable F2 port remains constant
and progress must come from the residual work. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {i j n : Nat} {B : Launch} {v : Pair.Trace B} {c : D}

theorem fixedAfter (h : Settled (a.total d s) (observable (u.cut n) d s)) (le : n ≤ j) :
    observable (u.cut j) d s = observable (u.cut n) d s := by
  induction le with
  | refl => rfl
  | @step i _ ih =>
    have now : Settled (a.total d s) (observable (u.cut i) d s) := ih.symm ▸ h
    exact (stays now).trans ih

theorem portFixed (h : Settled (a.total d s) (observable (u.cut n) d s)) (le : n ≤ j) (c : D) :
    CreditBridge.column a (u.state j) c d s = CreditBridge.column a (u.state n) c d s := by
  have eq := fixedAfter h le
  have retired (b) (hb : n ≤ b) (r) :
      (CreditBridge.column a (u.state b) c d s).retired r = true :=
    ((u.grows hb).port d r).retired (h.retired r)
  have finish (b) (hb : n ≤ b) (r) :
      (CreditBridge.column a (u.state b) c d s).complete r = a.total d s :=
    ((CreditBridge.reachSafe (u.reached b)).ports c d s |>.retired r (retired b hb r)).2
  have inject (x y : ForwardCredit.Port 8) (key : x.key = y.key) (num : x.total = y.total)
      (same : common x = common y) (done : x.complete = y.complete) : x = y := by
    cases x; cases y
    simp only [common,Shared.mk.injEq,Link.mk.injEq,ForwardCredit.Port.mk.injEq] at *
    obtain ⟨⟨r,t,p,i,j⟩,re,ret,ex⟩ := same
    exact ⟨key,num,r,t,p,re,done,ret,ex,i,j⟩
  exact inject _ _ rfl rfl eq (funext fun r => (finish j le r).trans (finish n (Nat.le_refl _) r).symm)

def AllSettled (v : Pair.Trace B) (c : D) (n : Nat) :=
  ∀ d s, Settled ((B.slice c).total d s) (commonAt v c d s n)

theorem residual (fair : v.Fair) (allDone : AllSettled v c n)
    (off : ¬ Complete (B.slice c) ((v.channel c).cut n)) :
    ¬ Rest (B.slice c) ((v.channel c).cut n) ∧
    (∀ j, n ≤ j → ∀ d s, CreditBridge.column (B.slice c) (v.state j c) c d s =
      CreditBridge.column (B.slice c) (v.state n c) c d s) ∧
    ∃ i, n ≤ i ∧ Effective v c i ∧ Chosen v c i ∧
      Internal ((v.channel c).cut i) ((v.channel c).cut (i+1)) := by
  have settled (d s) : Settled ((B.slice c).total d s) (observable ((v.channel c).cut n) d s) :=
    allDone d s
  refine ⟨fun rest => off (separate.mpr ⟨settled,rest⟩),fun _ le d s => portFixed (settled d s) le c,?_⟩
  obtain ⟨i,le,_,step⟩ := active v fair c n off
  refine ⟨i,le,step,engaged step,?_⟩
  apply Classical.byContradiction
  intro quiet
  exact step.strict (totalFields step.grows (fun d s =>
    (fixedAfter (settled d s) le).trans (fixedAfter (settled d s) (Nat.le_succ_of_le le)).symm) quiet).symm

theorem agreesAcross (fair : v.Fair)
    (off : ¬ Settled ((B.slice c).total d s) (commonAt v c d s n)) :
    ∃ i, n ≤ i ∧ Effective v c i ∧ Chosen v c i ∧
      CreditBridge.column (B.slice c) (v.state i c) c d s ≠
        CreditBridge.column (B.slice c) (v.state (i+1) c) c d s := by
  obtain ⟨i,le,_,changed,step,act⟩ := sharedChange v fair c d s n off
  exact ⟨i,le,step,act,fun same => changed (congrArg common same.symm)⟩

#assert_proof_axioms fixedAfter
#assert_proof_axioms portFixed
#assert_proof_axioms residual
#assert_proof_axioms agreesAcross
end Q1.Progress.Native.Joint
