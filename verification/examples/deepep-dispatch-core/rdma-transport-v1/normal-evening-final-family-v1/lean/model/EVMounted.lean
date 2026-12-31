import EVCoupled

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable (input : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)

def ProgramAt (reading : Provider v m) (first : First v m) :=
  let z := W2.Rise.model input size reading first.1
  let a := W2.Full.Canon.cells input reading.cold m
  let x := Retag.layered size reading first.1 a
  ModelAt input size reading first.1 a x ∧
  Retag.Relates size reading first.1 z x ∧ Retag.Transport z x ∧
  ∃ H Y, UnifiedCall input size reading first.1 (Posting.now v) H Y ∧
    ∀ J Z, BasisGraph z (Posting.now v) J Z → H = J ∧ Y = Z

structure Executed (v : Pair.Trace B) (m : Nat) : Prop where
  history : Timeline input size v m
  actual : ProgramAt input size (history.1.progress.readings m) history.1.progress.first

theorem execute (o : Outcome input size v m) : Executed input size v m := by
  obtain ⟨model,rel,transport,H0,Y0,g⟩ := o.result
  have progress := o.timeline.1.progress
  exact ⟨o.timeline,model,rel,transport,H0,Y0,
    linkCall input size (progress.readings m) progress.first.1 g,g.determined⟩

theorem run_iff : Executed input size v m ↔ Outcome input size v m :=
  ⟨fun x => resultOfTimeline input size x.history,execute input size⟩

theorem onlyRun {l : Nat} (a : Executed input size v m) (b : Executed input size v l) :
    l = m := a.history.2.1 l b.history.1

theorem completeAt (win : Timeline input size v m) : Executed input size v m :=
  execute input size (resultOfTimeline input size win)

theorem paidExample :
    let a := Independent.payload
    let b := Independent.fits
    let w := Independent.good
    let post := Posting.now w
    ∃ m, ∃ h : Provider w m, ∃ first : First w m,
      let z := W2.Rise.model a b h first.1
      Executed a b w m ∧ ∃ H Y,
        UnifiedCall a b h first.1 post H Y ∧
        ∃ x y, Repetition z post H Y x y ∧
          ExchangeRejected z post H Y x y .domain 0 ∧
          BytePath z post H Y y 1575 ∧ ¬ BytePath z post H Y y 1576 ∧
          reconstruct z post Y y .domain = 0 ∧
          ∃ probe0 probe1, Settled z post H Y probe0 probe1 ∧
            ∃ t send land i close report pack issue applyAt read request amount,
              Repayment z post H Y 0 1 0 4 probe1 t send land i close report pack issue applyAt read request amount ∧
              y.clock.pack = pack ∧ y.clock.send = send ∧ y.clock.land = land ∧ 0 < amount := by
  intro a b w post
  obtain ⟨m0,h0,first,o,H0,Y0,g,x,y,again,_,_,exchange,byte,pad,num,r0,r1,settled,
    t0,send,land,i0,close,report,pack,issue,applyAt,read,request,amount,bill,rest⟩ := inspectClient
  have main := linkCall a b h0 first.1 g
  exact ⟨m0,h0,first,execute a b o,H0,Y0,main,x,y,again,exchange,byte,pad,num,r0,r1,settled,
    t0,send,land,i0,close,report,pack,issue,applyAt,read,request,amount,repay g main.wire (by decide) bill,rest⟩

#assert_proof_axioms execute
#assert_proof_axioms run_iff
#assert_proof_axioms onlyRun
#assert_proof_axioms completeAt
#assert_proof_axioms paidExample
#print axioms paidExample
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
