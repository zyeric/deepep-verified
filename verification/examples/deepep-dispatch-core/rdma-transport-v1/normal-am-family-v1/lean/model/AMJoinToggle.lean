import AMJoinDirect

/-! Specify an arbitrary subset of the inspection dependencies.
There is exactly one least logical causal extension with those
decisions and exact physical agreement. It satisfies every compatible
clock family and has a past-closed lift with the same supplied graph. -/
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

local notation "model0" => W2.Rise.model u fit h done
variable (U : Event p → Event p → Prop)

def retain (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (n : Nat) (U : Event p → Event p → Prop) (i j : Event p) :=
  steps u cold p i j ∨ Decision p n i j ∧ U i j

def schedule (z : Supplied u fit h done) (U : Event p → Event p → Prop) (i j : Event p) :=
  retain u h.cold n U i j ∨ Sends p z.source i j

noncomputable def pick (z : Supplied u fit h done) (U : Event p → Event p → Prop) :=
  least (_root_.W2.Stream.trace u.bytes h.cold p) (schedule z U)

local notation "edges0" => schedule model0 U
local notation "req" => retain u h.cold n U
local notation "chosen" => pick model0 U

theorem keepBase : Builds u h.cold p req :=
  fun _ _ x => .edge (.inl x)

theorem subset (z : Supplied u fit h done) (edge : schedule z U i j) : closure z p i j :=
  edge.imp_left (Or.imp_right And.left)

theorem selected_iff (main : Endpoint model0) (dec : Decision p n i j) :
    (chosen).cause i j ↔ U i j := by
  refine ⟨?_,fun yes => Chain.edge (.inl (.inr ⟨dec,yes⟩))⟩
  cases dec with
  | copy a f =>
    intro path
    have edge := direct a main f edges0 (fun _ _ => subset U model0) path
    have unmarked (hit : Sends p (model0).source (probe a p).val
        (_root_.W2.Stream.load p a.issue f)) : False := by
      obtain ⟨e,_,l,_⟩ := hit
      exact ((((onGraph main).images p).domain _).mp ⟨e,l⟩).2 (probe a p).property
    rcases edge with ((adj|dep)|⟨_,yes⟩)|physical
    · have wr := read_left (checkReads u h.cold (probe a p)) adj.1
      have bad := wr.symm.trans (_root_.W2.Stream.loadActive u.bytes h.cold p a.issue f)
      contradiction
    · exact (unmarked (selected _ h.cold done dep)).elim
    · exact yes
    exact (unmarked physical).elim

theorem runs (main : Endpoint model0) :
    Running model0 p req chosen ∧ Running model0 p (steps u h.cold p) chosen ∧
      Realizes model0 p (model0).source.g.x.cause chosen ∧ Closed model0 p chosen := by
  have roots : Rooted model0 p edges0 :=
    fun a b e => rooted main p a b (subset U model0 e)
  have gen : Builds u h.cold p edges0 := fun _ _ step0 => .edge (.inl (.inl step0))
  refine ⟨rootedRun (onGraph main) roots gen (keepBase (h := h) U) (fun _ _ => Or.inl),
    rootedRun (onGraph main) roots gen (FieldOrder.self u h.cold p)
      (fun _ _ e => .inl (.inl e)),?_,?_⟩
  · exact fun _ _ _ _ a b => ⟨directed (onGraph main) roots a b,
      fun cause => Chain.edge (.inr ⟨_,_,a,b,cause⟩)⟩
  intro k i j active0 cause
  change Chain edges0 i j at cause
  exact witnessClosed main p k i j active0 (cause.enlarge (fun _ _ => subset U model0))

theorem clockFamily (main : Endpoint model0) (C : (Issue v → Nat) → Prop) :
    Joint model0 p C chosen ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t := by
  obtain ⟨_,run,agree,_⟩ := runs U main
  constructor
  · exact fun ok => (gateExact main).mp ⟨_,ok,agree⟩
  intro law
  refine ⟨run,fun _ _ _ _ a b => (agree _ _ _ _ a b).mp,?_⟩
  intro t mem
  apply (run.calendar t).mpr
  intro i j _ _ path
  change Chain edges0 i j at path
  exact clocks main ((gateExact main).mpr law) mem (path.enlarge (fun _ _ => subset U model0))

theorem leastCauses (act : Running z p req X) (agree : Realizes z p z.source.g.x.cause X)
    (edge : (pick z U).cause i j) : X.cause i j := by
  change Chain (schedule z U) i j at edge
  induction edge with
  | edge e =>
    rcases e with requested|⟨e,f,l,r,cause⟩
    · exact act.exactRun.full.valid.programOrderCausal requested
    exact (agree _ _ _ _ l r).mpr cause
  | join _ _ l r => exact act.exactRun.full.valid.causeTrans l r

#assert_proof_axioms keepBase
#assert_proof_axioms subset
#assert_proof_axioms selected_iff
#assert_proof_axioms runs
#assert_proof_axioms clockFamily
#assert_proof_axioms leastCauses
#print axioms leastCauses
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
