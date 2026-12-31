import AMGateWitness

/-! The clock domain for exact projection depends only on the control
trace and the completion cut. Each issue is bounded independently
by its receiver, later copies and reservations of later arrivals. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Posting Issue Ended)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p : Posting v}
    {t : Issue v → Nat} {C : (Issue v → Nat) → Prop}
local notation "model0" => W2.Rise.model u fit h done

inductive Ceiling (v : Pair.Trace B) (n : Nat) (i : Issue v) : Nat → Prop
  | finish (e : Ended v) (same : e.issue = i) : Ceiling v n i e.last
  | pack {d : D} (b : Visit v d n) (lt : i.start < b.clock.land) : Ceiling v n i b.clock.pack
  | copy {d : D} (b : Visit v d n) (lt : i.start < b.clock.copy) : Ceiling v n i b.clock.copy

def GateAt (v : Pair.Trace B) (n : Nat) (i : Issue v) (r : Nat) :=
  i.start ≤ r ∧ ∀ m, Ceiling v n i m → r ≤ m

def DeviceClocks (v : Pair.Trace B) (n : Nat) (t : Issue v → Nat) :=
  GateTest v n Issue.start ∧ ∀ i, GateAt v n i (t i)

theorem limitsOfLegal (cold : v.state 0 = Pair.initial B) (complete : v.Finished n)
    (legal : ByRead p t) (test : GateTest v n t) (i : Issue v) : GateAt v n i (t i) := by
  obtain ⟨a,ha⟩ := visit cold complete i
  have lo := a.copyLower legal
  rw [← a.started,ha] at lo
  refine ⟨lo,?_⟩
  intro m cap
  cases cap with
  | finish e same =>
    rw [← same]
    exact legal.upper e
  | pack b lt =>
    rw [← ha,a.started] at lt
    rw [← ha]
    exact test.putLand a b lt
  | copy b lt =>
    rw [← ha,a.started] at lt
    rw [← ha]
    exact test.putCopy a b lt

theorem deviceOfLimits (p : Posting v) (ok : DeviceClocks v n t) :
    ByRead p t ∧ GateTest v n t := by
  obtain ⟨init,law⟩ := ok
  refine ⟨⟨fun i _ => (law i).1,fun e => (law e.issue).2 _ (.finish e rfl)⟩,
    init.finish,init.landLand,?_,?_⟩
  · intro d d' a b lt
    exact (law a.issue).2 _ (.pack b (by rw [a.started]; exact lt))
  intro d d' a b lt
  exact (law a.issue).2 _ (.copy b (by rw [a.started]; exact lt))

theorem deviceProduct (cold : v.state 0 = Pair.initial B) (complete : v.Finished n) (p : Posting v) :
    ByRead p t ∧ GateTest v n t ↔ DeviceClocks v n t :=
  ⟨fun pair => ⟨initialOfAny pair.1 pair.2,limitsOfLegal cold complete pair.1 pair.2⟩,
    deviceOfLimits p⟩

theorem allDeviceClocks (main : Endpoint model0) (p : Posting v) :
    Joint model0 p C (exactDevice model0 p) ↔ ∀ t, C t → DeviceClocks v n t := by
  rw [fixedWitness_iff (onGraph main),gateExact main]
  exact forall_congr' fun _ => imp_congr_right fun _ => deviceProduct h.cold done p

theorem largestClockFamily (main : Endpoint model0) :
    (∀ p : Posting v, Joint model0 p (DeviceClocks v n) (exactDevice model0 p)) ∧
    ∀ p : Posting v, ∀ D, CompleteAgreement model0 p D → ∀ t, D t → DeviceClocks v n t :=
  ⟨fun p => (allDeviceClocks main p).mpr (fun _ mem => mem),
    fun p _ good => (allDeviceClocks main p).mp ((fixedWitness_iff (onGraph main)).mpr good)⟩

theorem deviceRange (cold : v.state 0 = Pair.initial B) (complete : v.Finished n)
    (init : GateTest v n Issue.start) (i : Issue v) (r : Nat) :
    (∃ t, DeviceClocks v n t ∧ t i = r) ↔ GateAt v n i r := by
  constructor
  · rintro ⟨t,law,rfl⟩
    exact law.2 i
  intro ok
  refine ⟨singleTick i r,⟨init,?_⟩,singleHere _ _⟩
  intro j
  by_cases eq : j = i
  · subst j
    rw [singleHere]
    exact ok
  rw [singleAway _ _ _ eq]
  exact limitsOfLegal cold complete (startDelay (Posting.now v)).byRead init j

#assert_proof_axioms limitsOfLegal
#assert_proof_axioms deviceOfLimits
#assert_proof_axioms deviceProduct
#assert_proof_axioms allDeviceClocks
#assert_proof_axioms largestClockFamily
#assert_proof_axioms deviceRange
#print axioms largestClockFamily
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
