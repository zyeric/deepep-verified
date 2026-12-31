import EVTwoVersions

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
set_option maxHeartbeats 1020000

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

/-- Both credit paths, bytes, two real results, failure of a universal
raw RF claim, and the parametric comparison theorems coexist. -/
theorem sevenTrace :
    let a := Independent.payload
    let b := Independent.fits
    let w := Independent.good
    let post := Posting.now w
    ∃ m, ∃ h : Provider w m, ∃ first : First w m,
      let z := W2.Rise.model a b h first.1
      FinishedCall a b w m ∧ ∃ H Y,
        Definite.Certified a b h first.1 post H Y ∧
        Definite.RawDifference a b h first.1 post H Y ∧
        ∃ x y, TwoVersions z post H Y x y ∧
          ExchangeRejected z post H Y x y .domain 0 ∧
          BytePath z post H Y y 1575 ∧ ¬ BytePath z post H Y y 1576 ∧
          ∃ probe0 probe1, ExampleRelay z post H Y probe0 probe1 ∧
            ∃ t send land i close report pack issue applyAt read request amount,
              Reclaimed z post H Y 0 1 0 4 probe1 t send land i close report pack issue applyAt read request amount ∧
              y.clock.pack = pack ∧ y.clock.send = send ∧ y.clock.land = land ∧
              0 < amount ∧
              ∃ j grant, Protection z post H Y 0 1 0 0 j ∧ Refund z post H Y 0 1 0 0 j grant ∧
                j ≤ applyAt ∧ (j = applyAt ↔ appliedPrefix w 1 0 0 applyAt = 0) := by
  intro a b w post
  obtain ⟨m0,h0,first,o,H0,Y0,g,x,y,again,_,_,exchange,byte,pad,_,r0,r1,settled,
    t0,send,land,i0,close,report,pack,issue,applyAt,read,request,amount,bill,pk,sn,ln,pos⟩ := inspectClient
  have main := Definite.certify a b h0 first.1 g
  have repay0 := reclaim g.strength.fixed g.recorded (repay g main.call.wire (by decide) bill)
  obtain ⟨j,scan,prior,paid,earlier,same,_⟩ := repay0.versions 0 (by decide) rfl
  exact ⟨m0,h0,first,finishCall a b o,H0,Y0,main,main.exception 0 x,
    x,y,twoVersions g again,exchange,byte,pad,r0,r1,
    exampleRelay main.call.wire.toSameExecution settled,
    t0,send,land,i0,close,report,pack,issue,applyAt,read,request,amount,repay0,pk,sn,ln,pos,
    j,scan,prior,paid,earlier,same.trans ⟨Nat.eq_zero_of_le_zero,fun eq => Nat.le_of_eq eq⟩⟩

#assert_proof_axioms sevenTrace
#print axioms sevenTrace
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
