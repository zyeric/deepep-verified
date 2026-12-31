import AMJoinDischarge

/-! A joint payment covers every older colliding ticket.
The new visit is fixed before old hands and fields are enumerated.
The same obligation applies to readers who only inspected a mask. -/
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

open EveningC.Reuse (Access)

structure Paid (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x y : Checks p) (b : Visit v d n) (c : D) (s : S) (r : R)
    (q t send land i close report vote issue amount pack newland : Nat) : Prop where
  row : Clearance z p F Y x y d c s r q t send land i close report vote issue amount pack newland
  choice :
    ((Y.readValue (.inr x)).testBit r.val = false ∧ Native.Skips (v.channel c) d r s close q ∧
      NoCopy v d c s r q i ∧ ∀ j, ¬ Decision p n x.val j) ∨
    ((Y.readValue (.inr x)).testBit r.val = true ∧ ∃ a : Visit v d n,
      SameControls a c s r q t send land i close ∧ probe a p = x ∧
      Discharged z p F Y a b close issue newland)

theorem paid (g : BasisGraph z p F Y) (b : Visit v d n)
    (next : EveningC.Identifies b.row c s r' q') (arrival : b.clock.land = newland)
    (lt : q < q') (slot : q%4 = q'%4) (window : pack < newland)
    (good : Clearance z p F Y x y d c s r q t send land i close report vote issue amount pack newland) :
    Paid z p F Y x y b c s r q t send land i close report vote issue amount pack newland := by
  refine ⟨good,?_⟩
  rcases good.record.branch with skip|⟨bit,a,control,eq,_⟩
  · exact .inl skip
  have prior := good.clocks
  exact .inr ⟨bit,a,control,eq,discharge g a b control.names next lt slot control.waited
    arrival (by omega) (by omega)⟩

structure Payer (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (y : Checks p) (d c : D) (s : S) (q' t' pack newland issue applyAt read request amount : Nat)
    (b : Visit v d n) : Prop where
  payment : Payment z p F Y y d c s q' t' pack newland issue applyAt read request amount
  target : ∃ r', EveningC.Identifies b.row c s r' q'
  schedule : b.clock.land = newland
  origin : F y = (z.source.m d).writer b.row (.rdma .mask)
  readers : ∀ q, q < q' → q%4 = q'%4 →
    ∃ t start lock mark send land,
      Account z p F Y y d c s q q' t t' start lock mark send land issue amount pack newland ∧
        ∀ r : R, ∃ i close report vote x,
          Paid z p F Y x y b c s r q t send land i close report vote issue amount pack newland

theorem payer (fixed0 : OnGraph z) (g : BasisGraph z p F Y)
    (target : CheckRecord z p strict0 chosen F Y y d c s r' q' t' send newland i close report)
    (w : InspectionWindow z p chosen F y d c s q' t' pack newland i)
    (large : 4 ≤ q') :
    ∃ issue applyAt read request amount b,
      Payer z p F Y y d c s q' t' pack newland issue applyAt read request amount b := by
  obtain ⟨i0,g0,h0,v0,m,pay⟩ := choosePayment fixed0 g target.key w large
  obtain ⟨r0,b,peer⟩ := selectedPeer g.actual fixed0 g.binds g.run target
  obtain ⟨_,_,check0⟩ := peer.row
  have event : Access (v.channel c) d s r0 q' .metadata b.clock.inspect := .inspect check0.logged
  have id := (identifiedProbe p event b).mpr check0.named
  have names := controlsOfVisit check0.token check0.actual id
  refine ⟨i0,g0,h0,v0,m,b,pay,⟨r0,id⟩,names.delivery,peer.writer,?_⟩
  intro q lt same
  obtain ⟨t,start,lock,mark,send0,land0,acc⟩ := pay.accounts q lt same
  refine ⟨t,start,lock,mark,send0,land0,acc,?_⟩
  intro r
  obtain ⟨b0,e,z0,k,x,ok⟩ := acc.all r
  exact ⟨b0,e,z0,k,x,paid g b id names.delivery lt same w.ordered.1 ok⟩

#assert_proof_axioms paid
#assert_proof_axioms payer
#print axioms payer
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
