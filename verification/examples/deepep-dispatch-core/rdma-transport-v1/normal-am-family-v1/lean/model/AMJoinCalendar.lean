import AMJoinFence

/-! Exact mapped order and inspection decisions can be supplied
together. The real extra decisions cost no clock beyond the sharp
device gate test, including for an empty family of proposed clocks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {C : (Issue v → Nat) → Prop}
local notation "model0" => W2.Rise.model u fit h done
local notation "chosen" => witness model0 p

theorem clocks (main : Endpoint model0) (agree : CompleteAgreement model0 p C)
    {t : Issue v → Nat} (mem : C t) (path : (chosen).cause i j) :
    stamp (raw u.bytes h.cold p t) i ≤ stamp (raw u.bytes h.cold p t) j := by
  have legal := ((gateExact main).mp agree t mem).1
  change Chain (closure model0 p) i j at path
  apply path.coarse (s := raw u.bytes h.cold p t)
  rintro a b ((step0|decide0)|physical)
  · exact coarseLinks u.bytes h.cold p t legal a b (inLinks u h.cold p a b step0)
  · exact Nat.le_of_lt (stampDecision u h.cold t decide0)
  exact forcedStamp (onGraph main) agree physical t mem

theorem chosen_iff (main : Endpoint model0) :
    Joint model0 p C chosen ↔ CompleteAgreement model0 p C := by
  refine ⟨fun q => ⟨_,q,reflects main p⟩,?_⟩
  intro agree
  have act := ordinary main p
  exact ⟨act,fun _ _ _ _ l r => (reflects main p _ _ _ _ l r).mp,
    fun t mem => (act.calendar t).mpr (fun _ _ _ _ => clocks main agree mem)⟩

theorem sharp (main : Endpoint model0) :
    Joint model0 p C chosen ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t :=
  (chosen_iff main).trans (gateExact main)

theorem both_iff (main : Endpoint model0) (p : Posting v)
    (F : Checks p → (model0).source.g.E) (binds : Bound model0 p F) :
    (∃ X Y, Joint model0 p C X ∧ Whole model0 p (guarded u h.cold p n) X F Y ∧
      ∀ k, Past Y (Live model0 p k)) ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t := by
  constructor
  · rintro ⟨X,_,q,all,_⟩
    exact (gateExact main).mp ⟨X,q,all.required⟩
  intro law
  refine ⟨witness model0 p,_,(sharp main).mpr law,
    whole (onGraph main) binds (witnessRun main p) (reflects main p),?_⟩
  exact fun k => (past_iff (onGraph main) F (witnessRun main p) (reflects main p)).mpr
    (witnessClosed main p k)

#assert_proof_axioms clocks
#assert_proof_axioms chosen_iff
#assert_proof_axioms sharp
#assert_proof_axioms both_iff
#print axioms both_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
