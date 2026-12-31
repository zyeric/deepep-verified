import AMJoinBill

/-! A real wrapped reservation has one sampled request and
one covering grant. Neither depends on the older ticket, ballot,
reader, field or cut under consideration. -/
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
    {p : Posting v}
    {F : Checks p → z.source.g.E}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

open Native.Joint (Ballot Prior Permitted Chosen)
open EveningC.Reuse (Reserved)
variable {d c : D} {s : S} {r r' : R}
    {q q' t t' send land i close report vote issue applyAt read request amount pack newland : Nat}
    {x y : Checks p} {Y : Execution (Carrier z p) Nat}
local notation "strict0" => guarded u h.cold p n
local notation "chosen" => witness z p

structure Account (z : Supplied u fit h done) (p : Posting v) (F : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (y : Checks p) (d c : D) (s : S)
    (q q' t t' start lock mark send land issue amount pack newland : Nat) : Prop where
  token : t < t'
  previous : Prior B c (v.channel c) d s q issue amount t start lock mark send land
  generation : q/4 < q'/4
  authorized : CreditBridge.Authority (v.channel c) d s t' pack q
  covered : q < Native.cache (v.channel c) d s t' (pack+1)
  all : ∀ r : R, ∃ i close report vote x,
    Clearance z p F Y x y d c s r q t send land i close report vote issue amount pack newland

structure Payment (z : Supplied u fit h done) (p : Posting v) (F : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (y : Checks p) (d c : D) (s : S)
    (q' t' pack newland issue applyAt read request amount : Nat) : Prop where
  permission : Permitted B c (v.channel c) d s t' pack issue applyAt read request amount
  target : ∀ r' : R, ∀ y' : Checks p, CheckKey y' d c s r' q' → F y' = F y
  clocks : issue < applyAt ∧ applyAt < read ∧ read ≤ pack ∧ pack < newland ∧ newland < n
  selected : Native.Joint.Chosen v c issue ∧ Native.Joint.Chosen v c applyAt ∧ Native.Joint.Chosen v c read ∧ Native.Joint.Chosen v c pack
  value : Native.cache (v.channel c) d s t' (pack+1) ≤ amount
  accounts : ∀ q, q < q' → q%4 = q'%4 →
    ∃ t start lock mark send land,
      Account z p F Y y d c s q q' t t' start lock mark send land issue amount pack newland

theorem accountAt (fixed0 : OnGraph z) (g : BasisGraph z p F Y)
    (next : CheckKey y d c s r' q') {j : Nat}
    (w : InspectionWindow z p chosen F y d c s q' t' pack newland j)
    (pay : Permitted B c (v.channel c) d s t' pack issue applyAt read request amount)
    (lt : q < q') (same : q%4 = q'%4) :
    ∃ t start lock mark send land,
      Account z p F Y y d c s q q' t t' start lock mark send land issue amount pack newland := by
  have earlier := Nat.lt_of_lt_of_eq lt w.reserved.ticket.symm
  have slot := same.trans (congrArg (fun x => x%4) w.reserved.ticket.symm)
  obtain ⟨t,start,lock,mark,send,land,small,prior⟩ := pay.earlier q earlier slot
  have old := pay.bill.rows q earlier slot
  have before := pay.bill.actual.cover.before
  have times := pay.bill.actual.clocks
  refine ⟨t,start,lock,mark,send,land,small,prior,by omega,old.1,old.2.1,?_⟩
  intro r
  obtain ⟨i,e,z0,k,row⟩ := prior.rows r
  exact ⟨i,e,z0,k,clear fixed0 g prior.identity row next w lt same (by omega)⟩

theorem choosePayment (fixed0 : OnGraph z) (g : BasisGraph z p F Y)
    (next : CheckKey y d c s r' q') {j : Nat}
    (w : InspectionWindow z p chosen F y d c s q' t' pack newland j)
    (large : 4 ≤ q') :
    ∃ issue applyAt read request amount,
      Payment z p F Y y d c s q' t' pack newland issue applyAt read request amount := by
  have ticket := w.reserved.ticket
  obtain ⟨a,b,c0,e,m,pay⟩ := EveningC.Reuse.wrap (q := q'-4) h.cold w.reserved.pack
    w.reserved.member (by omega) (by omega)
  have order := w.ordered
  refine ⟨a,b,c0,e,m,pay,?_,⟨pay.bill.actual.cover.before,pay.bill.actual.clocks.1,
    pay.bill.actual.clocks.2,order.1,by omega⟩,pay.bill.chosenAt,pay.bill.actual.cover.upper,
    fun _ => accountAt fixed0 g next w pay⟩
  intro r y' left
  exact (checkWriter_iff fixed0 g.binds left next).mpr ⟨rfl,rfl,rfl,rfl⟩

#assert_proof_axioms accountAt
#assert_proof_axioms choosePayment
#print axioms choosePayment
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
