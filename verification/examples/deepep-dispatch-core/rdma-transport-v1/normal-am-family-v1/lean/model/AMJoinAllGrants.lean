import AMJoinPaymentClient

/-! A single grant per new ticket covers all new visits, all older tickets in that slot, all their readers and every field. -/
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

variable {a b : Visit v d n}

theorem tiedTarget (fixed0 : OnGraph z) (g : BasisGraph z p F Y)
    (target : CheckRecord z p strict0 chosen F Y y d c s r' q' t' send newland i close report)
    (id : EveningC.Identifies b.row c s r q') :
    b.clock.land = newland ∧ b.clock.send = send ∧ b.row.item.token = t' ∧
      F y = (z.source.m d).writer b.row (.rdma .mask) ∧ Life z p F Y b := by
  obtain ⟨w,_,_,_,_,_,_,_,row⟩ :=
    byReader g.actual fixed0 g.binds g.run target.actual.path.inspect.live.2.2.2 r
  obtain ⟨eq,tx,rx,_,_⟩ := target.transport row
  have a0 := controlsOfVisit row.token row.actual id
  have key : CheckKey (probe b p) d c s r q' :=
    ⟨_,.inspect row.logged,(identifiedProbe p (.inspect row.logged) b).mp id⟩
  have src := (readersAgree g.actual fixed0 g.binds g.run target.key key).1
  exact ⟨a0.delivery.trans rx.symm,a0.submit.trans tx.symm,a0.token.trans eq.symm,
    src.trans (g.visits d b).reads.1,g.visits d b⟩

structure Uniform (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (y : Checks p) (d c : D) (s : S) (q' t' send' pack newland issue applyAt read request amount : Nat) :
    Prop extends Payment z p F Y y d c s q' t' pack newland issue applyAt read request amount where
  existsTarget : ∃ r', ∃ b : Visit v d n, EveningC.Identifies b.row c s r' q'
  every : ∀ r', ∀ b : Visit v d n, EveningC.Identifies b.row c s r' q' →
    b.clock.land = newland ∧ b.clock.send = send' ∧ b.row.item.token = t' ∧
      F y = (z.source.m d).writer b.row (.rdma .mask) ∧ Life z p F Y b
  history : ∀ q, q < q' → q%4 = q'%4 →
    ∃ t start lock mark send land,
      Account z p F Y y d c s q q' t t' start lock mark send land issue amount pack newland ∧
      ∀ r : R, ∃ i close report vote x,
        Clearance z p F Y x y d c s r q t send land i close report vote issue amount pack newland ∧
        (∀ r', ∀ b : Visit v d n, EveningC.Identifies b.row c s r' q' →
          Paid z p F Y x y b c s r q t send land i close report vote issue amount pack newland) ∧
        ∀ a : Visit v d n, EveningC.Identifies a.row c s r q →
          SameControls a c s r q t send land i close ∧ probe a p = x ∧
          ∀ r', ∀ b : Visit v d n, EveningC.Identifies b.row c s r' q' →
            Discharged z p F Y a b close issue newland

theorem uniform (fixed0 : OnGraph z) (g : BasisGraph z p F Y)
    (target : CheckRecord z p strict0 chosen F Y y d c s r' q' t' send newland i close report)
    (w : InspectionWindow z p chosen F y d c s q' t' pack newland i)
    (large : 4 ≤ q') :
    ∃ issue applyAt read request amount,
      Uniform z p F Y y d c s q' t' send pack newland issue applyAt read request amount := by
  obtain ⟨issue,applyAt,read,request,amount,b0,pay⟩ := payer fixed0 g target w large
  obtain ⟨r0,bid⟩ := pay.target
  refine ⟨issue,applyAt,read,request,amount,pay.payment,⟨r0,b0,bid⟩,
    fun _ _ id => tiedTarget fixed0 g target id,?_⟩
  intro q lt slot
  obtain ⟨t,start,lock,mark,send0,land0,acc⟩ := pay.payment.accounts q lt slot
  refine ⟨t,start,lock,mark,send0,land0,acc,?_⟩
  intro r
  obtain ⟨b,e,z0,k,x,ok⟩ := acc.all r
  refine ⟨b,e,z0,k,x,ok,fun _ a id =>
    paid g a id (tiedTarget fixed0 g target id).1 lt slot w.ordered.1 ok,?_⟩
  intro a id
  have control := controlsOfVisit ok.record.token ok.record.actual id
  have check0 := (identifiedProbe p (.inspect ok.record.logged) a).mp id
  refine ⟨control,Subtype.ext (check0.trans ok.record.named.symm),?_⟩
  intro r1 b1 targetId
  have times := ok.clocks
  have more := w.ordered
  exact discharge g a b1 id targetId lt slot control.waited
    (tiedTarget fixed0 g target targetId).1 (by omega) (by omega)

#assert_proof_axioms tiedTarget
#assert_proof_axioms uniform
#print axioms uniform
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
