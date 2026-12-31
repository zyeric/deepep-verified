import EVCall
import EVCopies

/-! One reservation, one exact credit, one data endpoint. Numbered
cuts are PRE-states throughout. RF here lives on the projected word
alphabet. It is never equated to a different carrier's RF by fiat. -/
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

def ExactCredit (v : Pair.Trace B) (m : Nat) (c d : D) (s : S)
    (t pack issue applyAt read amount : Nat) :=
  let a := Pulse.Node.put c (.credit d s) (applyAt+1)
  let r := Pulse.Node.get c (.credit d s) read (activeLane d)
  let P := Pulse.code v m
  let X := Pulse.run v m
  CreditBirth v c d s t pack issue applyAt read amount ∧
    P.access r = .read ∧ P.access a = .write ∧
    X.readsFrom r = a ∧ X.readValue r = amount ∧ P.writeValue a = amount ∧
    P.release a ∧ P.acquire r ∧ P.scopeCompatible a r ∧ X.cause a r ∧
    ∀ k, (maskX X (Pulse.live v m k)).cause a r ↔ read < k

structure Staged (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d c : D) (s : S) (q : Nat) (y : Checks p)
    (t send land i close report pack issue applyAt read request amount : Nat) : Prop where
  ticket : CoversTicket z p H Y d c s q y t send land i close report pack issue applyAt read request amount
  credit : ExactCredit v m c d s t pack issue applyAt read amount
  balance : amount = Native.cache (v.channel c) d s t (pack+1)
  queue : ∀ k, amount ∈ (cutAt v k).grants c d s ↔ issue < k ∧ k ≤ applyAt
  payload : ∀ k, landed (v.channel c) d s (land+1) ∈ (cutAt v k).data c d s ↔ send < k ∧ k ≤ land
  cursor : ∀ k,
    (byCut (raw u.bytes h.cold p Issue.start) k ((Join.witness z p).readsFrom y.val) ↔ pack < k) ∧
    (Live z p k (.inl (H y)) ↔ land < k) ∧
    (Live z p k (.inr y) ↔ i < k)
  older : ∀ j, j < q → j%4 = q%4 → j < amount ∧ ∀ r : R,
    ∃ x : Checks p, CheckKey x d c s r j ∧
      (∀ a : Checks p, CheckKey a d c s r j → a = x) ∧
      Live z p issue (.inr x) ∧ ¬ Live z p issue (.inl (H y)) ∧
      Y.coherence (.inl (H x)) (.inl (H y)) ∧
      ∀ k, (maskX Y (Live z p k)).cause (.inr x) (.inl (H y)) ↔ land < k

theorem staged
    (r : CoversTicket z p H Y d c s q y t send land i close report pack issue applyAt read request amount) :
    Staged z p H Y d c s q y t send land i close report pack issue applyAt read request amount := by
  have pay := r.2.2
  have bill := pay.permission.bill
  have path := r.1.actual.path
  have lt : read < m := by
    obtain ⟨_,_,a,b,c0⟩ := pay.clocks
    exact Nat.lt_of_le_of_lt a (Nat.lt_trans b c0)
  have cred : ExactCredit v m c d s t pack issue applyAt read amount := Pulse.credit h.words bill lt
  have birth : CreditBirth v c d s t pack issue applyAt read amount := cred.1
  have cross : Extra.Fifo.At (landed (ch) d s) land endpoint0 :=
    ⟨Nat.lt_of_le_of_lt path.covers.1 path.covers.2,rfl⟩
  refine ⟨r,cred,birth.amountValue.trans birth.value,
    Transit.grantAt h.cold birth.grant.issue birth.grant.amount,
    Transit.dataAt h.cold path.endpoint cross,?_,?_⟩
  · exact fun k => ⟨r.2.1.logical _ k,r.2.1.physical k,r.2.1.inspected k⟩
  intro j small slot
  obtain ⟨_,_,_,_,_,_,account,each⟩ := pay.history j small slot
  have paid : j < amount := by rw [birth.amountValue,birth.value]; exact account.covered
  refine ⟨paid,?_⟩
  intro a
  obtain ⟨_,_,_,_,x,ok,_,_⟩ := each a
  exact ⟨x,ok.record.key,ok.unique,ok.oldAtPayment.1,ok.oldAtPayment.2,ok.coherent,ok.cut⟩

theorem settled_iff :
    Staged z p H Y d c s q y t send land i close report pack issue applyAt read request amount ↔
      CoversTicket z p H Y d c s q y t send land i close report pack issue applyAt read request amount :=
  ⟨Staged.ticket,staged⟩

#assert_proof_axioms staged
#assert_proof_axioms settled_iff
#print axioms staged
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
