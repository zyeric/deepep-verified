import AMJoinRoot
import AMGateSteps

/-! An actually selected mask check is neither a copy nor a host
observation. Identify the exact check and its real landing, then
order it before *all* the loads for the selected copy. -/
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

open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (load pack)
variable {d : D} (x : Visit v d n)
local notation "model0" => W2.Rise.model u fit h done

def probe (p : Posting v) : Checks p :=
  ⟨checkMask p d x.row.item.point.channel x.row.item.source x.row.r x.row.item.ticket x.clock.inspect,
    d,x.row.item.point.channel,x.row.item.source,x.row.r,x.row.item.ticket,x.clock.inspect,
    .inspect x.line.path.inspect,rfl⟩

theorem sourceProbe (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) :
    (_root_.W2.Stream.trace u.bytes cold p).fromWrite (probe x p).val = pack p x.issue .mask := rfl

theorem instant (z : Supplied u fit h done) (p : Posting v) (k : Nat) :
    Live z p k (.inr (probe x p)) ↔ x.clock.inspect < k :=
  checkTime (p := p) u h.cold Issue.start (.inspect x.line.path.inspect) k

theorem writerProbe (fixed0 : OnGraph z) (binds : Bound z p F) :
    F (probe x p) = (z.source.m d).writer x.row (.rdma .mask) := by
  let a : Channel.Port v n := ⟨d,x,.data (.rdma .mask)⟩
  have hit := binds (probe x p)
  rw [sourceProbe] at hit
  exact ((fixed0.images p).exactPair _ _ _ _ hit (.wr a)).mp rfl

theorem crossLoad (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (f : CommVerify.DeepEP.Normal.F) :
    (W2.Rise.model u fit h done).source.g.x.cause
      (((W2.Rise.model u fit h done).source.m d).writer x.row (.rdma .mask))
      (((W2.Rise.model u fit h done).source.m d).read x.row (.rdma f)) := by
  let m := EveningC.Reference.mapping v d n
  apply (cellCause_iff u fit h done (m.writer x.row (.rdma .mask))
    (m.read x.row (.rdma f))).mpr
  change EveningC.SerialCut.lt (EveningC.Reference.time h.cold (m.writer x.row (.rdma .mask)))
    (EveningC.Reference.time h.cold (m.read x.row (.rdma f)))
  unfold m
  rw [EveningC.Reference.writeTime]
  change EveningC.SerialCut.lt (2*(EveningC.Reference.clock h.cold x.row).land,0)
    (2*(EveningC.Reference.clock h.cold x.row).copy,0)
  rw [EveningC.Reference.ofLine (cold := h.cold) x.line]
  have ord := x.line.ordered
  unfold EveningC.SerialCut.lt
  omega

inductive Decision (p : Posting v) (n : Nat) : Event p → Event p → Prop
  | copy {d : D} (x : Visit v d n) (f : CommVerify.DeepEP.Normal.F) :
      Decision p n (probe x p).val (load p x.issue f)

theorem strictDecision (main : Endpoint model0) (e : Decision p n i j) :
    Strict u h.cold (model0).source i j := by
  cases e with
  | copy y f =>
    let a : Channel.Port v n := ⟨_,y,.data (.rdma .mask)⟩
    let b : Channel.Port v n := ⟨_,y,.data (.rdma f)⟩
    have l : rootOf u h.cold (probe y p).val = pack p y.issue .mask :=
      (ite_eq_left (probe y p).property).trans (sourceProbe y u h.cold p)
    have r : rootOf u h.cold (load p y.issue f) = load p y.issue f :=
      untouched ((onGraph main).images p) (.rd b)
    unfold Strict
    rw [l,r]
    exact ⟨_,_,.wr a,.rd b,crossLoad y u fit h done f⟩

theorem beforeDecision (fixed0 : OnGraph z) (e : Decision p n i j)
    (live : Seen z p k j) : Seen z p k i := by
  cases e with
  | copy y f =>
    let b : Channel.Port v n := ⟨_,y,.data (.rdma f)⟩
    have later : y.clock.copy < k :=
      (b.gates z p Issue.start fixed0.base.endpoint fixed0.host k).readAt.mp (occurred fixed0 live)
    have ord := y.line.ordered
    exact ⟨.inr (probe y p),rfl,(instant y z p k).mpr (by omega)⟩

theorem stampDecision (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (t : Issue v → Nat) (e : Decision p n i j) :
    stamp (raw u.bytes cold p t) i < stamp (raw u.bytes cold p t) j := by
  cases e with
  | copy y f =>
    change 2*y.clock.inspect/2 < 2*y.issue.start/2
    rw [y.started]
    have ord := y.line.ordered
    omega

#assert_proof_axioms sourceProbe
#assert_proof_axioms instant
#assert_proof_axioms writerProbe
#assert_proof_axioms crossLoad
#assert_proof_axioms strictDecision
#assert_proof_axioms beforeDecision
#assert_proof_axioms stampDecision
#print axioms stampDecision
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
