import AMClash

/-! Factor all retimings of a fixed execution into independent tests.
At a completed issue only its latest permitted value has to be tested.
A sent issue with no completion can be delayed without bound. For it
the exact test excludes active outgoing causes leaving its deposits. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Issue Posting Ended Event deposit active date byCut)
open _root_.W2.Mask (Family)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}

/-- No independence is required among internal choices. We require
attainment of one endpoint at a time, keeping all other issues early. -/
structure ClockLimits (p : Posting v) (C : (Issue v → Nat) → Prop)
    (bound : Ended v → Nat) : Prop where
  initial : C Issue.start
  lower : ∀ tick, C tick → ∀ x : p.Written, x.val.start ≤ tick x.val
  upper : ∀ tick, C tick → ∀ e : Ended v, tick e.issue ≤ bound e
  attained : ∀ e : Ended v, C (singleTick e.issue (bound e))
  free : ∀ x : p.Written, (∀ e : Ended v, e.issue ≠ x.val) →
    ∀ n, x.val.start ≤ n → C (singleTick x.val n)

theorem readLimits (p : Posting v) : ClockLimits p (ByRead p) Ended.last := by
  refine ⟨(startDelay p).byRead,fun _ h x => h.lower _ x.property,fun _ h => h.upper,?_,?_⟩
  · intro e
    apply (singleByRead_iff p (p.done e) e.last).mpr
    refine ⟨Nat.le_of_lt e.after,?_⟩
    intro y same
    exact Nat.le_of_eq (congrArg Ended.last (y.key e same)).symm
  intro x none n le
  exact (singleByRead_iff p x n).mpr ⟨le,fun e eq => (none e eq).elim⟩

theorem strictLimits (p : Posting v) :
    ClockLimits p (Delay p) (fun e => e.last-1) := by
  refine ⟨startDelay p,fun _ h x => h.lower _ x.property,?_,?_,?_⟩
  · intro tick h e
    have before := h.prior e
    omega
  · intro e
    have after := e.after
    apply (singleDelay_iff p (p.done e) (e.last-1)).mpr
    refine ⟨show e.issue.start ≤ e.last-1 by omega,?_⟩
    intro y same
    have eq : y.last = e.last := congrArg Ended.last (y.key e same)
    omega
  intro x none n le
  exact (singleDelay_iff p x n).mpr ⟨le,fun e eq => (none e eq).elim⟩

section Times
variable (a : ∀ d, Direct.Bytes B d) (cold : v.state 0 = Pair.initial B)
    (p : Posting v)
local notation "base" => _root_.W2.Stream.trace a cold p
local notation "trial" => raw a cold p
local notation "early" => raw a cold p Issue.start

theorem stampCases (i : Event p) :
    (∀ tick, stamp (trial tick) i = stamp early i) ∨
    ∃ x : p.Written, ∃ f : F, i = deposit p x f := by
  rcases i with left | buf | (x|r) | rest
  · exact .inl (fun _ => rfl)
  · exact .inl (fun _ => rfl)
  · exact .inr ⟨x.1,x.2,rfl⟩
  · exact .inl (fun _ => rfl)
  exact .inl (fun _ => rfl)

theorem stampStart (tick : Issue v → Nat) (lower : ∀ x : p.Written, x.val.start ≤ tick x.val)
    (i : Event p) : stamp early i ≤ stamp (trial tick) i := by
  rcases stampCases a cold p i with same|⟨x,f,rfl⟩
  · exact Nat.le_of_eq (same tick).symm
  rw [depositStamp,depositStamp]
  exact lower x

theorem stampOutside (x : p.Written) (n : Nat) (j : Event p)
    (outside : ¬ ∃ f : F, j = deposit p x f) :
    stamp (trial (singleTick x.val n)) j = stamp early j := by
  rcases stampCases a cold p j with same|⟨y,f,rfl⟩
  · exact same _
  have ne : y.val ≠ x.val := by
    intro eq
    have key : y = x := Subtype.ext eq
    exact outside ⟨f,congrArg (fun z => deposit p z f) key⟩
  rw [depositStamp,depositStamp]
  exact singleAway _ _ _ ne

def Confined (X : Execution (Event p) Nat) (x : p.Written) :=
  ∀ f j, active base j → X.cause (deposit p x f) j → ∃ g, j = deposit p x g

theorem unboundedConfined {X : Execution (Event p) Nat} (x : p.Written)
    (safe : ∀ n, x.val.start ≤ n → NoBack (trial (singleTick x.val n)) X) :
    Confined a cold p X x := by
  intro f j on0 edge
  apply Classical.byContradiction
  intro outside
  let n := x.val.start + stamp early j + 1
  have le : x.val.start ≤ n := by unfold n; omega
  have h := safe n le (deposit p x f) j (depositActive a cold p x f) on0 edge
  rw [depositStamp,singleHere,stampOutside a cold p x n j outside] at h
  unfold n at h
  omega

/-- At a cause from a delayed deposit, the other endpoint is either in
the same group, or is as early as possible in the corresponding test.
This includes arbitrary extra causes on the supplied execution. -/
theorem limitsNoBack_iff {C : (Issue v → Nat) → Prop} {bound : Ended v → Nat}
    (limits : ClockLimits p C bound) (X : Execution (Event p) Nat) :
    (∀ tick, C tick → NoBack (trial tick) X) ↔
      NoBack early X ∧
      (∀ e : Ended v, NoBack (trial (singleTick e.issue (bound e))) X) ∧
      ∀ x : p.Written, (∀ e : Ended v, e.issue ≠ x.val) → Confined a cold p X x := by
  constructor
  · intro good
    exact ⟨good _ limits.initial,fun e => good _ (limits.attained e),
      fun x none => unboundedConfined a cold p x
        (fun n le => good _ (limits.free x none n le))⟩
  rintro ⟨first,one,free⟩ tick allowed i j left right edge
  have start := stampStart a cold p tick (limits.lower tick allowed) j
  rcases stampCases a cold p i with fixed|⟨x,f,rfl⟩
  · rw [fixed tick]
    exact Nat.le_trans (first i j left right edge) start
  by_cases together : ∃ g, j = deposit p x g
  · obtain ⟨g,rfl⟩ := together
    exact Nat.le_of_eq ((depositStamp a cold p tick x f).trans
      (depositStamp a cold p tick x g).symm)
  by_cases done : ∃ e : Ended v, e.issue = x.val
  · obtain ⟨e,eq⟩ := done
    have key : p.done e = x := Subtype.ext eq
    subst x
    have atLast := one e (deposit p (p.done e) f) j left right edge
    have away : stamp (trial (singleTick e.issue (bound e))) j = stamp early j :=
      stampOutside a cold p (p.done e) (bound e) j together
    rw [depositStamp] at atLast
    change singleTick e.issue (bound e) e.issue ≤ _ at atLast
    rw [singleHere,away] at atLast
    rw [depositStamp]
    exact Nat.le_trans (limits.upper tick allowed e) (Nat.le_trans atLast start)
  have none : ∀ e : Ended v, e.issue ≠ x.val := fun e eq => done ⟨e,eq⟩
  exact (together (free x none f j right edge)).elim
end Times

section Families
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def ClockFamily (R : Event p → Event p → Prop) (X : Execution (Event p) Nat)
    (tick : Issue v → Nat) :=
  Family (maskP (ordered (program base) R) (active (trial tick)))
    (maskX X (active (trial tick))) (date (trial tick)) (byCut (trial tick))

theorem singleLimits_iff (g : Generates u cold p R)
    (ok : Consistent (ordered (program base) R) X)
    {C : (Issue v → Nat) → Prop} {bound : Ended v → Nat} (limits : ClockLimits p C bound) :
    (∀ tick, C tick → ClockFamily u cold p R X tick) ↔
      ClockFamily u cold p R X Issue.start ∧
      (∀ e : Ended v, ClockFamily u cold p R X (singleTick e.issue (bound e))) ∧
      ∀ x : p.Written, (∀ e : Ended v, e.issue ≠ x.val) → Confined u.bytes cold p X x := by
  have familyAt (tick) : ClockFamily u cold p R X tick ↔ NoBack (trial tick) X :=
    window_given u cold p tick g ok
  have both := limitsNoBack_iff u.bytes cold p limits X
  constructor
  · intro all
    obtain ⟨first,one,free⟩ := both.mp (fun tick h => (familyAt tick).mp (all tick h))
    exact ⟨(familyAt _).mpr first,fun e => (familyAt _).mpr (one e),free⟩
  rintro ⟨first,one,free⟩ tick h
  exact (familyAt tick).mpr (both.mpr ⟨(familyAt _).mp first,
    fun e => (familyAt _).mp (one e),free⟩ tick h)

theorem singleWindow_iff (g : Generates u cold p R)
    (ok : Consistent (ordered (program base) R) X) :
    (∀ tick, ByRead p tick → ClockFamily u cold p R X tick) ↔
      ClockFamily u cold p R X Issue.start ∧
      (∀ e : Ended v, ClockFamily u cold p R X (singleTick e.issue e.last)) ∧
      ∀ x : p.Written, (∀ e : Ended v, e.issue ≠ x.val) → Confined u.bytes cold p X x :=
  singleLimits_iff u cold p g ok (readLimits p)

theorem singleStrict_iff (g : Generates u cold p R)
    (ok : Consistent (ordered (program base) R) X) :
    (∀ tick, Delay p tick → ClockFamily u cold p R X tick) ↔
      ClockFamily u cold p R X Issue.start ∧
      (∀ e : Ended v, ClockFamily u cold p R X (singleTick e.issue (e.last-1))) ∧
      ∀ x : p.Written, (∀ e : Ended v, e.issue ≠ x.val) → Confined u.bytes cold p X x :=
  singleLimits_iff u cold p g ok (strictLimits p)
end Families

#assert_proof_axioms readLimits
#assert_proof_axioms strictLimits
#assert_proof_axioms stampCases
#assert_proof_axioms stampStart
#assert_proof_axioms stampOutside
#assert_proof_axioms unboundedConfined
#assert_proof_axioms limitsNoBack_iff
#assert_proof_axioms singleLimits_iff
#assert_proof_axioms singleWindow_iff
#assert_proof_axioms singleStrict_iff
#print axioms singleWindow_iff
#print axioms singleStrict_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
