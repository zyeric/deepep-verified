import AMDelayCases
import DLagFuture

/-! The two deposits below are actual writes for distinct completed
issues on a single fair run. Delaying just one write group strictly
reverses their observed order, still before both receive deadlines. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Access)
open _root_.W2.Stream (Issue Posting Ended Event deposit active)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}

noncomputable def singleTick (x : Issue v) (n : Nat) (i : Issue v) :=
  if i = x then n else i.start

theorem singleHere (x : Issue v) (n : Nat) : singleTick x n x = n :=
  ite_eq_left rfl

theorem singleAway (x : Issue v) (n : Nat) (i : Issue v) (ne : i ≠ x) :
    singleTick x n i = i.start := ite_eq_right ne

theorem startDelay (p : Posting v) : Delay p Issue.start :=
  ⟨fun _ _ => Nat.le_refl _,fun e => e.after⟩

theorem singleDelay_iff (p : Posting v) (x : p.Written) (n : Nat) :
    Delay p (singleTick x.val n) ↔
      x.val.start ≤ n ∧ ∀ e : Ended v, e.issue = x.val → n < e.last := by
  constructor
  · intro h
    have bound := h.lower x.val x.property
    rw [singleHere] at bound
    refine ⟨bound,?_⟩
    intro e eq
    have last := h.prior e
    rw [eq,singleHere] at last
    exact last
  rintro ⟨lo,hi⟩
  constructor
  · intro i _
    by_cases eq : i = x.val
    · rw [eq,singleHere]
      exact lo
    exact Nat.le_of_eq (singleAway x.val n i eq).symm
  intro e
  by_cases eq : e.issue = x.val
  · rw [eq,singleHere]
    exact hi e eq
  rw [singleAway _ _ _ eq]
  exact e.after

theorem singleByRead_iff (p : Posting v) (x : p.Written) (n : Nat) :
    ByRead p (singleTick x.val n) ↔
      x.val.start ≤ n ∧ ∀ e : Ended v, e.issue = x.val → n ≤ e.last := by
  constructor
  · intro h
    have bound := h.lower x.val x.property
    rw [singleHere] at bound
    refine ⟨bound,?_⟩
    intro e eq
    have last := h.upper e
    rw [eq,singleHere] at last
    exact last
  rintro ⟨lo,hi⟩
  constructor
  · intro i _
    by_cases eq : i = x.val
    · rw [eq,singleHere]
      exact lo
    exact Nat.le_of_eq (singleAway x.val n i eq).symm
  intro e
  by_cases eq : e.issue = x.val
  · rw [eq,singleHere]
    exact hi e eq
  rw [singleAway _ _ _ eq]
  exact Nat.le_of_lt e.after

theorem depositStamp (a : ∀ d, Direct.Bytes B d) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (tick : Issue v → Nat) (x : p.Written) (f : F) :
    stamp (raw a cold p tick) (deposit p x f) = tick x.val := by
  change 2*tick x.val / 2 = tick x.val
  omega

theorem depositActive (a : ∀ d, Direct.Bytes B d) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (x : p.Written) (f : F) :
    active (_root_.W2.Stream.trace a cold p) (deposit p x f) := by
  change Access.write ≠ .other
  intro h
  cases h

section Lag
local notation "runL" => DispatchNegative.Lag.late
local notation "seedL" => DLayout.seed DispatchNegative.Lag.launch

theorem lagRows :
    (runL).Fair ∧ (∃ n, 32 < n ∧ (runL).Finished n) ∧
      ∃ x y : Ended runL,
        x.issue.start = 14 ∧ y.issue.start = 25 ∧ x.last = 31 ∧ y.last = 31 := by
  obtain ⟨_,fair,_,n,after,_,done,_,_,x,y,_,_,lx,ly,_,_,fx,fy⟩ :=
    DispatchNegative.Lag.sample
  let ex : Ended runL := ⟨⟨0,0,Tapes.firstL,lx.observed.member,lx.observed.locate,
    lx.observed.action⟩,x,⟨n,lx⟩⟩
  let ey : Ended runL := ⟨⟨0,0,Tapes.lastL,ly.observed.member,ly.observed.locate,
    ly.observed.action⟩,y,⟨n,ly⟩⟩
  exact ⟨fair,⟨n,after,done.1⟩,ex,ey,rfl,rfl,fx,fy⟩

variable (p : Posting runL)
local notation "baseL" => _root_.W2.Stream.trace (DLayout.SharedInput.bytes seedL) (v := runL) rfl p
local notation "clockL" => raw (DLayout.SharedInput.bytes seedL) (v := runL) rfl p

theorem lagDates (f : F) :
    ∃ x y : Ended runL,
      let b := singleTick x.issue 30
      let i := deposit p (p.done x) f
      let j := deposit p (p.done y) f
      x.last = 31 ∧ y.last = 31 ∧ Delay p b ∧
        stamp (clockL Issue.start) i = 14 ∧ stamp (clockL Issue.start) j = 25 ∧
        stamp (clockL b) i = 30 ∧ stamp (clockL b) j = 25 := by
  obtain ⟨x,y,sx,sy,fx,fy⟩ := lagRows.2.2
  have ne : y.issue ≠ x.issue := by
    intro eq
    have bad := congrArg Issue.start eq
    rw [sy,sx] at bad
    exact (by decide : (25 : Nat) ≠ 14) bad
  have good : Delay p (singleTick x.issue 30) := by
    apply (singleDelay_iff p (p.done x) 30).mpr
    refine ⟨show x.issue.start ≤ 30 by omega,?_⟩
    intro e eq
    have key := e.key x eq
    rw [key,fx]
    decide
  refine ⟨x,y,fx,fy,good,?_,?_,?_,?_⟩
  · exact (depositStamp (DLayout.SharedInput.bytes seedL) (v := runL) rfl p Issue.start (p.done x) f).trans sx
  · exact (depositStamp (DLayout.SharedInput.bytes seedL) (v := runL) rfl p Issue.start (p.done y) f).trans sy
  · exact (depositStamp (DLayout.SharedInput.bytes seedL) (v := runL) rfl p (singleTick x.issue 30) (p.done x) f).trans
      (singleHere x.issue 30)
  exact (depositStamp (DLayout.SharedInput.bytes seedL) (v := runL) rfl p (singleTick x.issue 30) (p.done y) f).trans
    ((singleAway _ _ _ ne).trans sy)

theorem lagClash (f : F) :
    ∃ a b : Issue runL → Nat, ∃ i j : Event p,
      Delay p a ∧ Delay p b ∧ active baseL i ∧ active baseL j ∧
        stamp (clockL a) i < stamp (clockL a) j ∧
        stamp (clockL b) j < stamp (clockL b) i := by
  obtain ⟨x,y,_,_,good,ai,aj,bi,bj⟩ := lagDates p f
  refine ⟨Issue.start,singleTick x.issue 30,deposit p (p.done x) f,deposit p (p.done y) f,
    startDelay p,good,
    depositActive (DLayout.SharedInput.bytes seedL) (v := runL) rfl p (p.done x) f,
    depositActive (DLayout.SharedInput.bytes seedL) (v := runL) rfl p (p.done y) f,?_,?_⟩
  · rw [ai,aj]
    decide
  rw [bj,bi]
  decide
end Lag

#assert_proof_axioms singleHere
#assert_proof_axioms singleAway
#assert_proof_axioms startDelay
#assert_proof_axioms singleDelay_iff
#assert_proof_axioms singleByRead_iff
#assert_proof_axioms depositStamp
#assert_proof_axioms depositActive
#assert_proof_axioms lagRows
#assert_proof_axioms lagDates
#assert_proof_axioms lagClash
#print axioms lagClash
end Q1.Progress.Output.Dispatch.Late.Night.AM
