import EVWireRelay

/-! Every wrapped reservation has one actual payment. Its cached
request is shared by all older tickets in the slot, on all readers.
Both the original proof of clearance and the path through a control
write/read pair name the very same old inspection. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Pulse (Node Reads Writes)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {y : Checks p} {d c : D} {s : S} {r : R}
    {q t send land i close report pack issue applyAt read request amount : Nat}
local notation "rel0" => Join.guarded u h.cold p n
local notation "logic0" => Join.witness z p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

structure FundedRelay (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (y : Checks p) (d c : D) (s : S)
    (q t send pack land issue applyAt read request amount : Nat) : Prop where
  original : Uniform z p H Y y d c s q t send pack land issue applyAt read request amount
  origin : CreditBirth v c d s t pack issue applyAt read amount
  sampled : amount = Native.cache (v.channel c) d s t (pack+1)
  edge : observe z p H (takeAt c d s read) (.inl (H y))
  all : ∀ old, old < q → old%4 = q%4 →
    ∃ token start lock mark tx rx,
      Account z p H Y y d c s old q token t start lock mark tx rx issue amount pack land ∧
      ∀ lane : R, ∃ check close report vote x,
        Clearance z p H Y x y d c s lane old token tx rx check close report vote issue amount pack land ∧
        Relay z p H Y (.inr x) (giveAt c d s applyAt) (takeAt c d s read) (.inl (H y)) amount ∧
        (∀ k, Passing (maskP (code z p H) (slice z p k)) (maskX (run z p H Y) (slice z p k))
          (.inl (.inr x)) (.inr (giveAt c d s applyAt)) (.inr (takeAt c d s read))
            (.inl (.inl (H y))) amount ↔ land < k) ∧
        ∀ lane', ∀ b : Visit v d n, EveningC.Identifies b.row c s lane' q →
          Paid z p H Y x y b c s lane old token tx rx check close report vote issue amount pack land

theorem fundedRelay (fixed0 : OnGraph z)
    (target : CheckRecord z p rel0 logic0 H Y y d c s r q t send land i close report)
    (window : InspectionWindow z p logic0 H y d c s q t pack land i)
    (pay : Uniform z p H Y y d c s q t send pack land issue applyAt read request amount)
    (wrap : 4 ≤ q) :
    FundedRelay z p H Y y d c s q t send pack land issue applyAt read request amount := by
  obtain ⟨iA,_,rp,pl,last⟩ := pay.clocks
  have bound := Nat.lt_of_le_of_lt rp (Nat.lt_trans pl last)
  have bill := pay.permission.bill
  have version := receiptCreditBirth bill h.words bound
  have sampled := version.amountValue.trans version.value
  have room := bill.actual.room
  rw [window.reserved.ticket] at room
  have ask : Reads v n (takeAt c d s read) := ⟨bound,version.asked⟩
  have obs : observe z p H (takeAt c d s read) (.inl (H y)) :=
    ⟨ask,fun k seen => Nat.lt_trans (Nat.lt_of_le_of_lt rp pl) ((window.physical k).mp seen),
      .reserve target.key wrap window.reserved bill.sampled rp bill.lastRead room⟩
  have rf : Pulse.source v (takeAt c d s read) = giveAt c d s applyAt :=
    Pulse.source_iff.mpr version.birth
  have put : Writes v n (giveAt c d s applyAt) := rf ▸ (Pulse.backed h.words ask).1
  have value : Pulse.number v (giveAt c d s applyAt) =
      Native.cache (v.channel c) d s t (pack+1) := version.birth.value.trans version.value
  refine ⟨pay,version,sampled,obs,?_⟩
  intro old lt slot
  obtain ⟨token,start,lock,mark,tx,rx,acc,witnesses⟩ := pay.history old lt slot
  refine ⟨token,start,lock,mark,tx,rx,acc,?_⟩
  intro lane
  obtain ⟨check,closed,reported,vote,x,clearance,paid0,_⟩ := witnesses lane
  have since : issue ≤ Pulse.clock (giveAt c d s applyAt) :=
    Nat.le_trans (Nat.le_of_lt iA) (Nat.le_succ _)
  have pub : publish z p H (.inr x) (giveAt c d s applyAt) :=
    ⟨put,grows fixed0 since _ clearance.oldAtPayment.1,
      .grant clearance.record.key (Nat.lt_of_lt_of_eq acc.covered value.symm)⟩
  have flow := relay (Y := Y) fixed0 pub rf obs version.amountValue.symm
  exact ⟨check,closed,reported,vote,x,clearance,flow,
    fun k => (flow.through k).trans (window.physical k),paid0⟩

def WiredLedger (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop :=
  ∀ d c s q, q < (B.slice c).total d s → 4 ≤ q →
    ∃ y t send land i close report pack issue applyAt read request amount,
      CheckRecord z p (Join.guarded u h.cold p n) (Join.witness z p) H Y y d c s 0 q t send land i close report ∧
      InspectionWindow z p (Join.witness z p) H y d c s q t pack land i ∧
      FundedRelay z p H Y y d c s q t send pack land issue applyAt read request amount

theorem wiredLedger (fixed0 : OnGraph z) (g : Recorded z p H Y) : WiredLedger z p H Y := by
  intro d c s q high wrap
  obtain ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,target,window,pay⟩ :=
    g.grants d c s q high wrap
  exact ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,target,window,
    fundedRelay fixed0 target window pay wrap⟩

#assert_proof_axioms fundedRelay
#assert_proof_axioms wiredLedger
#print axioms wiredLedger
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
