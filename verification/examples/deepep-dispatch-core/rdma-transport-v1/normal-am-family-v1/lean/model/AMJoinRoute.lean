import AMJoinPoints

/-! The supplied canonical gear really has a full-wait route.
Derive the three edges from the actual inner events. A provider
using the independent visibility constructor need not have them. -/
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

variable {d : D} (x : Visit v d n)
local notation "model0" => W2.Rise.model u fit h done
local notation "g" => EveningC.Reference.gear v d n
local notation "m" => EveningC.Reference.mapping v d n

theorem fullRoute (main : Endpoint model0) :
    (∀ f, (model0).source.g.x.cause (EveningC.peer ((model0).source.m d) x.row f) (((model0).source.w d).drain x.row)) ∧
      (model0).source.g.x.cause (((model0).source.w d).drain x.row) (((model0).source.w d).publish x.row) ∧
      (model0).source.g.x.cause (((model0).source.w d).publish x.row) (((model0).source.w d).consume x.row) := by
  have _ := main
  have ord := (EveningC.Reference.clocked h.cold x.row).ordered
  constructor
  · intro f
    refine (cellCause_iff u fit h done (EveningC.peer m x.row f) ((g).drain x.row)).mpr ?_
    change EveningC.SerialCut.lt (EveningC.Reference.time h.cold (EveningC.peer m x.row f))
      (2*(EveningC.Reference.clock h.cold x.row).wait,0)
    rw [EveningC.Reference.peerTime]
    exact .inl (by omega)
  constructor
  · refine (cellCause_iff u fit h done ((g).drain x.row) ((g).publish x.row)).mpr ?_
    exact Or.inl (show 2*(EveningC.Reference.clock h.cold x.row).wait <
      2*(EveningC.Reference.clock h.cold x.row).publish by omega)
  refine (cellCause_iff u fit h done ((g).publish x.row) ((g).consume x.row)).mpr ?_
  exact Or.inl (show 2*(EveningC.Reference.clock h.cold x.row).publish <
    2*(EveningC.Reference.clock h.cold x.row).read by omega)

variable {Y : Execution (Carrier z p) Nat}
open CommVerify.DeepEP.Normal (Use)
open W2.Full (Op)

theorem cycleAt (good : Whole z p (guarded u h.cold p n) X F Y)
    (route : (∀ f, z.source.g.x.cause (EveningC.peer (z.source.m d) x.row f)
       ((z.source.w d).drain x.row)) ∧
      z.source.g.x.cause ((z.source.w d).drain x.row) ((z.source.w d).publish x.row) ∧
      z.source.g.x.cause ((z.source.w d).publish x.row) ((z.source.w d).consume x.row))
    (f : CommVerify.DeepEP.Normal.F) (a : Use) :
    let N := node z p x
    let Q := Y.cause
    Q (.inr (probe x p)) (N (.load f)) ∧
    Q (N (.load f)) (N (.fill f)) ∧ Q (N (.fill f)) (N .ready) ∧
    Q (N .ready) (N .fire) ∧ Q (N .fire) (N (.pull a.field)) ∧
    Q (N (.pull a.field)) (N (.put a)) ∧ Q (N (.put a)) (N .drain) ∧
    Q (N .drain) (N .publish) ∧ Q (N .publish) (N .consume) ∧
    Q (N .consume) (N (.slot a)) ∧ Q (N (.slot a)) (N .finish) := by
  let b : Channel.Port v n := ⟨d,x,.data (.rdma f)⟩
  have prov := z.source.provider d
  have fl := prov.flight
  have links := prov.links
  have ok := z.source.g.ok
  have lift {e w : z.source.g.E} := (good.physical e w).mpr
  exact ⟨good.valid.programOrderCausal (.inr ⟨(probe x p).val,b.rd p,rfl,Channel.Image.rd b,
    Or.inr (Decision.copy x f)⟩),lift ((fl.inbound x.row f).cause ok),
    lift ((fl.arrived x.row f).cause ok),lift ((fl.issued x.row).cause ok),
    lift ((fl.reads x.row a.field).cause ok),lift ((links.deposit x.row a.field).cause ok),
    lift (route.1 a.field),lift route.2.1,lift route.2.2,
    lift ((links.beginRead x.row a).cause ok),lift ((links.endRead x.row a).cause ok)⟩

#assert_proof_axioms fullRoute
#assert_proof_axioms cycleAt
#print axioms cycleAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
