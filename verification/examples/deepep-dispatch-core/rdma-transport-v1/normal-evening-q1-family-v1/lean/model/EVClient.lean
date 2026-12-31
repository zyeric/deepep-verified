import EVBilled
import EVMarkCase

/-! Two witnesses. The first binds a real reused slot and equal
payloads to the very same logged grant. The second keeps an actual
failed mark in the history of a completed run. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open N9.CoordinatorWindow.Projected (activeLane)
open Extra.Fifo (landed)
open WireLog (cutAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d c : D} {s : S} {q t send land i close report pack issue applyAt read request amount : Nat}
    {y : Checks p}
local notation "order0" => Join.guarded u h.cold p m
local notation "chosen" => Join.witness z p
local notation "ch" => v.channel c
local notation "endpoint0" => landed (ch) d s (land+1)
local notation "maskX" => _root_.W2.Mask.execution

open Independent (good fits)
local notation "p0" => Posting.now good
local notation "input0" => Independent.payload

theorem wrappedClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model input0 fits h first.1
      Timeline input0 fits good m ∧ Transit.Scheduled good ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ H Y, Realized z p0 H Y ∧
        ∃ a b, Repetition z p0 H Y a b ∧ ExchangeRejected z p0 H Y a b .domain 0 ∧
          ∃ x y, Settled z p0 H Y x y ∧
            x ≠ probe a p0 ∧ y ≠ probe b p0 ∧
            Y.readsFrom (.inr x) = Y.readsFrom (.inr (probe a p0)) ∧
            Y.readsFrom (.inr y) = Y.readsFrom (.inr (probe b p0)) ∧
            ∃ t send land i close report pack issue applyAt read request amount,
              Billed z p0 H Y 0 1 0 4 y t send land i close report pack issue applyAt read request amount ∧
              b.clock.pack = pack ∧ b.clock.send = send ∧ b.clock.land = land ∧
              0 < amount ∧ Live z p0 issue (.inr x) ∧ ¬ Live z p0 issue (.inl (H y)) ∧
              ∀ k, (maskX Y (Live z p0 k)).cause (.inr x) (.inl (H y)) ↔ land < k := by
  obtain ⟨m,h0,first,strong,_,answer,H0,Y0,g,a,b,again,_⟩ := recordedClient
  have r := realize (share strong g)
  have prog := strong.fixed.base.endpoint.progress
  have line := (timeline_iff input0 fits h0.cold _).mpr (arrive input0 fits prog)
  have rank := again.first.reader.trans again.second.reader.symm
  have diff : originKey a ≠ originKey b := by
    intro eq
    have same := sameVisit a b rank (.inl eq)
    exact Nat.lt_irrefl _ (show a.row.item.point.index < a.row.item.point.index by
      have lt := again.lt
      rwa [← same] at lt)
  obtain ⟨x,y,wrap,dx,dy,ex,ey⟩ := again.skipped
  obtain ⟨y',t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,bill⟩ :=
    billing r 0 1 0 4 (by decide +kernel) (by decide)
  have same := bill.ticket.1.key.only wrap.newer.key
  subst y'
  obtain ⟨_,pb,sb,lb,_⟩ := bill.targets 1 b again.second
  obtain ⟨pos,history⟩ := bill.older 0 (by decide) rfl
  obtain ⟨x',_,unique,hold,absent,_,cut⟩ := history 0
  have was := unique x wrap.older.key
  subst x'
  exact ⟨m,h0,first,line,(Transit.services h0.cold).mpr prog.service,answer,H0,Y0,r,
    a,b,again,exchangeRejected r.rows a b rank diff .domain 0
      (congrArg Fin.val again.first.sender) (congrArg Fin.val again.second.sender),
    x,y,Join.settled strong.fixed g.toBasisGraph wrap,dx,dy,ex,ey,
    t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,bill,pb,sb,lb,pos,hold,absent,cut⟩

theorem markClient :
    ∃ w m, Viability.PairedSame MarkCase.tape w 4 ∧ 4 < m ∧ Timeline input0 fits w m ∧
      Transit.Scheduled w ∧
      WireLog.stepAt MarkCase.tape MarkCase.failedTick = WireLog.stepAt w MarkCase.failedTick ∧
      (WireLog.stepAt w MarkCase.failedTick).FailedCAS Independent.B 0 0 0 ∧
      w.state 4 = w.state 3 := by
  obtain ⟨w,m,prefix0,lt,prog,eq,failed,stay,_⟩ := MarkCase.completionWithFailure
  have init := (prog.readings m).cold
  exact ⟨w,m,prefix0,lt,(timeline_iff input0 fits init m).mpr (arrive input0 fits prog),
    (Transit.services init).mpr prog.service,eq,failed,stay⟩

#assert_proof_axioms wrappedClient
#assert_proof_axioms markClient
#print axioms wrappedClient
#print axioms markClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
