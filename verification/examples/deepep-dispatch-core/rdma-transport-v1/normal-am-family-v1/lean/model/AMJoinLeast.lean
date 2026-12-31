import AMJoinGraph

/-! A least joint causal relation, beyond the minimum on just the
shared events. Both the unmapped supplied controls and all extra
inspection reads are included. All valid competitors have the same
complete RF, values and coherence on the augmented carrier. -/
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

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {Y : Execution (Carrier z p) Nat}
local notation "strict0" => guarded u h.cold p n
local notation "least0" => witness z p
local notation "choice0" => combined z p least0 F

theorem lowerLogical (act : Running z p strict0 X) (agree : Realizes z p z.source.g.x.cause X)
    (path : (least0).cause i j) : X.cause i j := by
  change Chain (closure z p) i j at path
  induction path with
  | edge edge =>
    rcases edge with left|⟨a,b,l,r,cause⟩
    · exact act.exactRun.full.valid.programOrderCausal left
    exact (agree _ _ _ _ l r).mpr cause
  | join _ _ l r => exact act.exactRun.full.valid.causeTrans l r

theorem lowerUnion (act : Running z p strict0 X) (join : Whole z p strict0 X F Y)
    (path : (choice0).cause a b) : Y.cause a b := by
  have via {i j : Event p} {a b : Carrier z p} (l : Match z p i a) (r : Match z p j b)
      (edge : (least0).cause i j) :=
    (join.logical i j a b l r).mp (lowerLogical act join.required edge)
  cases a <;> cases b
  · exact (join.physical _ _).mpr path
  · rename_i e y
    obtain ⟨i,w,m,le,edge⟩ := path
    have tail := via (i := i) (j := y.val) (a := .inl w) (b := .inr y) m rfl edge
    rcases le with rfl|before
    · exact tail
    exact join.valid.causeTrans ((join.physical _ _).mpr before) tail
  · rename_i x e
    obtain ⟨j,w,m,edge,le⟩ := path
    have pre := via (i := x.val) (j := j) (a := .inr x) (b := .inl w) rfl m edge
    rcases le with rfl|after
    · exact pre
    exact join.valid.causeTrans pre ((join.physical _ _).mpr after)
  rename_i x y
  exact via (i := x.val) (j := y.val) (a := .inr x) (b := .inr y) rfl rfl path

theorem fixedData (fixed0 : OnGraph z) (binds : Bound z p F)
    (act : Running z p R X) (join : Whole z p R X F Y) :
    (choice0).readsFrom = Y.readsFrom ∧ (choice0).readValue = Y.readValue ∧
      (choice0).coherence = Y.coherence := by
  have same (x : Checks p) := checkRead join fixed0 binds act x
  refine ⟨?_,?_,?_⟩
  · funext a
    cases a with
    | inl e => exact (join.physicalData e).1.symm
    | inr x => exact (same x).source.symm
  · funext a
    cases a with
    | inl e => exact (join.physicalData e).2.symm
    | inr x =>
      have valid : (sch).access x.val = .read := checkReads u h.cold x
      exact (act.exactRun.full.reads x.val valid).loaded.symm.trans (same x).loaded.symm
  funext a b
  apply propext
  cases a <;> cases b
  · exact (join.physicalCo _ _).symm
  all_goals
    constructor
    · intro impossible; cases impossible
    intro co
    obtain ⟨l,r,_⟩ := join.valid.coherenceTyped co
    first | contradiction | (change (.read : CommVerify.EventGraph.Access) = .write at l; contradiction) | (change (.read : CommVerify.EventGraph.Access) = .write at r; contradiction)

def Minimum (z : Supplied u fit h done) (p : Posting v) (F : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) :=
  ∀ X Z, Running z p (guarded u h.cold p n) X → Whole z p (guarded u h.cold p n) X F Z →
    (∀ i j, (witness z p).cause i j → X.cause i j) ∧
    (∀ a b, Y.cause a b → Z.cause a b) ∧
    Y.readsFrom = Z.readsFrom ∧ Y.readValue = Z.readValue ∧ Y.coherence = Z.coherence

theorem minimum (fixed0 : OnGraph z) (binds : Bound z p F) : Minimum z p F choice0 :=
  fun _ _ act join =>
    ⟨fun _ _ => lowerLogical act join.required,fun _ _ => lowerUnion act join,
      fixedData fixed0 binds act join⟩

#assert_proof_axioms lowerLogical
#assert_proof_axioms lowerUnion
#assert_proof_axioms fixedData
#assert_proof_axioms minimum
#print axioms minimum
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
