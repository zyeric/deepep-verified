import EVEndToEnd
import AMSevenReuse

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
set_option maxHeartbeats 1600000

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

theorem placement {q t : Nat} (a : Visit good 0 m)
    (id0 : EveningC.Identifies a.row 1 0 1 q)
    (loc : Output.row Independent.B 0 1 0 1 q = 2+q)
    (key : (Output.keys Independent.B 0 1)[2+q]? = some (0,t)) :
    a.row.item.point.index = q ∧ number a = 2+q ∧ originKey a = (0,t) := by
  have rank := id0.reader
  have at0 : number a = 2+q := by
    unfold number Output.Item.row
    rw [id0.sender,id0.channel,id0.absolute,rank,loc]
  have trueKey : (Output.keys Independent.B 0 a.row.r)[number a]? = some (originKey a) :=
    a.row.actual.source
  rw [rank,at0,key] at trueKey
  have at1 : number a = 2+a.row.item.point.index := by
    obtain ⟨⟨r,e,actual⟩,l,path⟩ := a
    change r = 1 at rank
    subst r
    have tag : e.point.channel = 1 := id0.channel
    exact AM.Reuse.rowSeven actual (by cases h : e.point with | mk c j => simp only [h] at tag; rw [tag])
  exact ⟨Nat.add_left_cancel (at1.symm.trans at0),at0,(Option.some.inj trueKey).symm⟩

variable {h0 : Provider good m} {fin : good.Finished m}
    {z0 : Supplied input0 fits h0 fin} {post : Posting good}
    {f0 : Checks post → z0.source.g.E} {X0 : Execution (Carrier z0 post) Nat}
    {a b : Visit good 0 m}

theorem placeBoth (case0 : Repetition z0 post f0 X0 a b) :
    (a.row.item.point.index = 0 ∧ number a = 2 ∧ originKey a = (0,2)) ∧
    (b.row.item.point.index = 4 ∧ number b = 6 ∧ originKey b = (0,6)) :=
  ⟨placement a case0.first (by decide +kernel) (by decide +kernel),
    placement b case0.second (by decide +kernel) (by decide +kernel)⟩

#assert_proof_axioms placement
#assert_proof_axioms placeBoth
#print axioms placeBoth
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
