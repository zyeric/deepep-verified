import AMWindow
import NWClients

/-! A concrete hit separates the wait, strict supply, tied supply and
missed-cut cases. These clocks are observations of the complete control
trace. No online or hardware implementation of them is claimed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (Use)
open EveningC.SerialCut (program prior)
open _root_.W2.Stream (Posting Issue Ended deposit take fetch byCut active date)
open _root_.W2.Mask (Family)
open _root_.W2.Open (Intervals)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

variable {B : Launch} {v : Pair.Trace B}

/-- Pick a clock for completed issues. An issue which never completes
is posted at its own start. The trace determines the completion uniquely. -/
noncomputable def clockAt (choose : Ended v → Nat) (i : Issue v) : Nat :=
  if h : ∃ e : Ended v, e.issue = i then choose h.choose else i.start

theorem clockAt_end (choose : Ended v → Nat) (e : Ended v) :
    clockAt choose e.issue = choose e := by
  have done : ∃ f : Ended v, f.issue = e.issue := ⟨e,rfl⟩
  rw [clockAt,dite_eq_left done]
  exact congrArg choose (done.choose.key e done.choose_spec)

theorem clockAt_lower (choose : Ended v → Nat) (bound : ∀ e, e.issue.start ≤ choose e)
    (i : Issue v) : i.start ≤ clockAt choose i := by
  by_cases found : ∃ e : Ended v, e.issue = i
  · rw [clockAt,dite_eq_left found]
    have h := bound found.choose
    rw [found.choose_spec] at h
    exact h
  have eq : clockAt choose i = i.start := by rw [clockAt,dite_eq_right found]
  exact Nat.le_of_eq eq.symm

noncomputable def latest (i : Issue v) := clockAt (fun e => e.last-1) i
noncomputable def tied (i : Issue v) := clockAt (fun e => e.last) i
noncomputable def overdue (i : Issue v) := clockAt (fun e => e.last+1) i

theorem latestAt (e : Ended v) : latest e.issue = e.last-1 :=
  clockAt_end (fun e => e.last-1) e

theorem tiedAt (e : Ended v) : tied e.issue = e.last := clockAt_end (fun e => e.last) e

theorem overdueAt (e : Ended v) : overdue e.issue = e.last+1 :=
  clockAt_end (fun e => e.last+1) e

theorem latestDelay (p : Posting v) : Delay p latest := by
  constructor
  · exact fun i _ => clockAt_lower (fun e => e.last-1)
      (fun e => by have := e.after; omega) i
  intro e
  rw [latestAt]
  have := e.after
  omega

theorem tiedByRead (p : Posting v) : ByRead p tied :=
  ⟨fun i _ => clockAt_lower (fun e => e.last) (fun e => Nat.le_of_lt e.after) i,
    fun e => Nat.le_of_eq (tiedAt e)⟩

theorem overdueLower (i : Issue v) : i.start ≤ overdue i :=
  clockAt_lower (fun e => e.last+1) (fun e => Nat.le_of_lt (Nat.lt_succ_of_lt e.after)) i

theorem latestAfter (e : Ended v) : e.time.wait < latest e.issue := by
  obtain ⟨_,q⟩ := e.evidence
  rw [latestAt]
  have order := q.ordered
  unfold Ended.last
  omega

theorem latestPublish (e : Ended v) : e.time.publish < latest e.issue := by
  obtain ⟨_,q⟩ := e.evidence
  rw [latestAt]
  have order := q.ordered
  unfold Ended.last
  omega

theorem latestStrict (e : Ended v) (q : Posting v) : q.tick e.issue < latest e.issue :=
  Nat.lt_of_le_of_lt (q.mature e).2 (latestAfter e)

theorem copyPositive (e : Ended v) : 0 < e.issue.start := by
  obtain ⟨_,q⟩ := e.evidence
  change 0 < e.issue.item.clock
  rw [← q.action]
  have order := q.ordered
  omega

section
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "baseP" => ordered (program base) (links u cold p)
local notation "baseX" => least base (links u cold p)

def fixedFamily (tick : Issue v → Nat) :=
  Family (maskP baseP (active (trial tick))) (maskX baseX (active (trial tick)))
    (date (trial tick)) (byCut (trial tick))

def someFamily (tick : Issue v → Nat) :=
  ∃ seen, Family (maskP baseP (active (trial tick))) (maskX baseX (active (trial tick)))
    (date (trial tick)) seen

structure DeadlineCases (e : Ended v) (t : Use) : Prop where
  original : Consistent baseP baseX
  actual : (baseX).readsFrom (take p e t) = deposit p (p.done e) t.field
  strict : Delay p latest
  beyondWait : ∀ q : Posting v, q.tick e.issue < latest e.issue
  beyondPublication : e.time.publish < latest e.issue
  oldSeen : byCut base (e.time.wait+1) (deposit p (p.done e) t.field)
  absent : ¬ byCut (trial latest) (e.time.wait+1) (deposit p (p.done e) t.field)
  ready : byCut (trial latest) e.last (deposit p (p.done e) t.field)
  laterCuts : fixedFamily u cold p latest
  tiedCuts : fixedFamily u cold p tied
  opposite : prior (trial tied) (take p e t) (deposit p (p.done e) t.field)
  noInterval : ¬ Intervals (trial tied)
  wrongSource : ∀ Y, Consistent (program (trial tied)) Y →
    Y.readsFrom (take p e t) ≠ deposit p (p.done e) t.field
  lateLower : ∀ i, p.sent i → i.start ≤ overdue i
  lateFailure :
    ¬ Consistent (maskP baseP (byCut (trial overdue) (e.last+1)))
      (maskX baseX (byCut (trial overdue) (e.last+1)))
  noLate : ¬ someFamily u cold p overdue
  earlyValid : ∀ k, Consistent (maskP baseP (byCut (trial (fun _ => 0)) k))
    (maskX baseX (byCut (trial (fun _ => 0)) k))
  noEarly : ¬ someFamily u cold p (fun _ => 0)

theorem eachDeadline (e : Ended v) (t : Use) : DeadlineCases u cold p e t := by
  have g := linksGenerate u cold p
  have ok := least_ok (_root_.W2.Stream.spans u.bytes cold p) (linksSub u cold p)
    (generated u cold g)
  have late : e.last < overdue e.issue :=
    Nat.lt_of_lt_of_eq (Nat.lt_succ_self e.last) (overdueAt e).symm
  have equal : e.last ≤ tied e.issue := Nat.le_of_eq (tiedAt e).symm
  refine ⟨ok,rfl,latestDelay p,latestStrict e,latestPublish e,?_,?_,?_,
    (window_iff u cold p latest).mpr (latestDelay p).byRead,
    (window_iff u cold p tied).mpr (tiedByRead p),
    (rawReverse u.bytes cold p tied e t).mpr equal,?_,
    fun _ good => rawFuture u.bytes cold p tied e t equal good,
    fun i _ => overdueLower i,
    rawMissing u.bytes cold p overdue e t late (links u cold p) (X := baseX) rfl,?_,
    (window_cuts_iff u cold p (fun _ => 0) g ok).mpr (fun _ => Nat.zero_le _),?_⟩
  · exact (_root_.W2.Mask.wr.mp ((_root_.W2.Stream.posted u.bytes cold p (p.done e) t.field).mpr
      (Nat.lt_succ_of_le (p.mature e).2))).1
  · intro early
    exact Nat.not_lt_of_ge (latestAfter e)
      ((rawPosted u.bytes cold p latest (p.done e) t.field (e.time.wait+1)).mp early)
  · exact (rawPosted u.bytes cold p latest (p.done e) t.field e.last).mpr
      ((latestDelay p).prior e)
  · intro ints
    exact Nat.not_lt_of_ge equal ((rawSupply u.bytes cold p tied e t).mp
      (ints.spans (take p e t) rfl).supply)
  · intro later
    exact Nat.not_le_of_lt late (((window_any_iff u cold p overdue).mp later).upper e)
  intro premature
  exact Nat.not_le_of_lt (copyPositive e)
    (((window_any_iff u cold p (fun _ => 0)).mp premature).lower e.issue (p.mature e).1)
end

/-- The explicit one-hit client has a nonempty complete prefix.
All four deposit clocks use the very same least execution. -/
theorem deadlineOne :
    ∃ m, Success (DLayout.seed Probe.one) Probe.fastFits.fits Probe.fast m ∧
      ∀ p : Posting Probe.fast,
        let u := DLayout.seed Probe.one
        let X := least (_root_.W2.Stream.trace u.bytes (v := Probe.fast) rfl p)
          (links u (v := Probe.fast) rfl p)
        ∃ e : Ended Probe.fast, e.last < m ∧ e.issue.d = 0 ∧ e.issue.r = 0 ∧
          e.issue.item.key Probe.one = (0,0) ∧
          ∃ j value, e.dest = (0,0,j) ∧ X.readValue (fetch p e (.x 0)) = value ∧
            Cell X m 0 0 0 0 j (.x 0) value ∧ DeadlineCases u (v := Probe.fast) rfl p e (.x 0) := by
  obtain ⟨m,success,rows⟩ := Examples.one
  refine ⟨m,success,?_⟩
  intro p
  let u := DLayout.seed Probe.one
  have old := (_root_.W2.Stream.allCuts u.bytes (v := Probe.fast) rfl p).2.1 m
  obtain ⟨j,value,e,lt,d,r,key,dest,got⟩ := rows m (Nat.le_refl _) p _ old (.x 0)
  exact ⟨e,lt,d,r,key,j,value,dest,got,⟨e,lt,d,r,key,dest,got⟩,
    eachDeadline u (v := Probe.fast) rfl p e (.x 0)⟩

#assert_proof_axioms clockAt_end
#assert_proof_axioms clockAt_lower
#assert_proof_axioms latestAt
#assert_proof_axioms tiedAt
#assert_proof_axioms overdueAt
#assert_proof_axioms latestDelay
#assert_proof_axioms tiedByRead
#assert_proof_axioms overdueLower
#assert_proof_axioms latestAfter
#assert_proof_axioms latestPublish
#assert_proof_axioms latestStrict
#assert_proof_axioms copyPositive
#assert_proof_axioms eachDeadline
#assert_proof_axioms deadlineOne
#print axioms deadlineOne
end Q1.Progress.Output.Dispatch.Late.Night.AM
