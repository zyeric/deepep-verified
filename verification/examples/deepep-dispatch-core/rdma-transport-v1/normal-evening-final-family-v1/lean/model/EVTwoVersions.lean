import EVTwoRows
import EVWireWitness

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open WireBridge
open Extra.Fifo (Cross)
open WireLog
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable {c : D} {q cut land send close report pack issue applyAt read request amount : Nat}
    {x y : Checks p}
local notation "rule" => Join.guarded u h.cold p m
local notation "orig" => Join.witness z p
local notation "mx0" => _root_.W2.Mask.execution
local notation "mp0" => _root_.W2.Mask.program

open Independent (good fits)
local notation "input0" => Independent.payload

variable {h0 : Provider good m} {fin : good.Finished m}
    {z0 : Supplied input0 fits h0 fin} {post : Posting good}
    {f0 : Checks post → z0.source.g.E} {X0 : Execution (Carrier z0 post) Nat}
    {a b : Visit good 0 m}

structure TwoVersions (z : Supplied input0 fits h0 fin)
    (p : Posting good) (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x y : Visit good 0 m) : Prop where
  visits : Repetition z p H Y x y
  one : x.row.item.point.index = 0 ∧ number x = 2 ∧ originKey x = (0,2)
  two : y.row.item.point.index = 4 ∧ number y = 6 ∧ originKey y = (0,6)
  equalDomain : reconstruct z p Y x .domain = 0 ∧ reconstruct z p Y y .domain = 0
  data : reconstruct z p Y x (.x 7) = 18 ∧ reconstruct z p Y y (.x 7) = 26
  sameSlot : ∃ j write read, HeadAtRow z p H Y x j ∧ ReuseRelay z p H Y x y write read ∧
    x.clock.finish ≤ j ∧ j ≤ write ∧ write < read ∧ read < y.clock.copy

theorem twoVersions (g : Resolved z0 post f0 X0) (case0 : Repetition z0 post f0 X0 a b) :
    TwoVersions z0 post f0 X0 a b := by
  obtain ⟨left,right⟩ := placeBoth case0
  have slot : a.row.item.point.index % 4 = b.row.item.point.index % 4 := by rw [left.1,right.1]
  obtain ⟨j,head,_⟩ := firstHead g.strength.fixed g.recorded a
  obtain ⟨w,r,flow,le,_⟩ := head.uses b case0.same.1.symm case0.same.2.symm case0.lt slot
  have spec (e : Visit good 0 m) (t : Nat) (rank : e.row.r = 1) (key : originKey e = (0,t)) (f : F) :
      reconstruct z0 post X0 e f = outputWord input0 0 1 0 t f := by
    rw [rebuilt e g.recorded,resultWord,rank,key]
  have xval := spec a 2 case0.first.reader left.2.2
  have yval := spec b 6 case0.second.reader right.2.2
  refine ⟨case0,left,right,⟨xval .domain,yval .domain⟩,⟨?_,?_⟩,
    j,w,r,head,flow,head.first.bounds.1,le,flow.selected.bounds.2⟩
  · exact (xval _).trans ((fromInput input0 0 1 0 2 (.x 7)).symm.trans
      ((DLayout.seedWord Independent.B 0 1 0 2 7).trans (by decide +kernel)))
  exact (yval _).trans ((fromInput input0 0 1 0 6 (.x 7)).symm.trans
    ((DLayout.seedWord Independent.B 0 1 0 6 7).trans (by decide +kernel)))

#assert_proof_axioms twoVersions
#print axioms twoVersions
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
