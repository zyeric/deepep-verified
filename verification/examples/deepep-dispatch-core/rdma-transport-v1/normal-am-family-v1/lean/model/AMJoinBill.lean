import AMJoinCustomer

/-! Reconcile every actual vote with the inspection in the same
joined execution. The report crossing and close, not just the ticket
or transport, are determined by the original clock. -/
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

theorem ballotRecord (fixed0 : OnGraph z) (g : BasisGraph z p F Y)
    (tok : Native.Joint.Token B c d s t q)
    (ballot : Ballot (v.channel c) d s r q amount issue send land i close report vote) :
    ∃ x : Checks p, (∀ w : Checks p, CheckKey w d c s r q → w = x) ∧
      CheckRecord z p strict0 chosen F Y x d c s r q t send land i close report := by
  have high := ballot.path.inspect.live.2.2.2
  obtain ⟨x,only,t',send',land',i',close',report',rec0⟩ :=
    byReader g.actual fixed0 g.binds g.run high r
  obtain ⟨a,b,c0,e,f⟩ := Native.Joint.uniqueSequence rec0.actual.path ballot.path
  have tt := (rec0.token.same tok rfl rfl).2
  subst t'
  subst send'
  subst land'
  subst i'
  subst close'
  subst report'
  exact ⟨x,only,rec0⟩

structure Clearance (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x y : Checks p) (d c : D) (s : S) (r : R)
    (q t send land i close report vote issue amount pack newland : Nat) : Prop where
  record : CheckRecord z p (guarded u h.cold p n) (witness z p) F Y
    x d c s r q t send land i close report
  unique : ∀ w : Checks p, CheckKey w d c s r q → w = x
  ballot : Ballot (v.channel c) d s r q amount issue send land i close report vote
  clocks : land < i ∧ i < close ∧ close < report ∧ report < vote ∧ vote < issue ∧ issue < pack
  scheduled : Native.Joint.Chosen v c i ∧ Native.Joint.Chosen v c close ∧ Native.Joint.Chosen v c report ∧ Native.Joint.Chosen v c vote
  held : ∀ k, i ≤ k → k ≤ report → CreditBridge.present ((v.channel c).state k) d s q
  before : Y.cause (.inr x) (.inl (F y))
  coherent : Y.coherence (.inl (F x)) (.inl (F y))
  oldAtPayment : Live z p issue (.inr x) ∧ ¬ Live z p issue (.inl (F y))
  cut : ∀ k, (maskX Y (Live z p k)).cause (.inr x) (.inl (F y)) ↔ newland < k

theorem clear (fixed0 : OnGraph z) (g : BasisGraph z p F Y)
    (tok : Native.Joint.Token B c d s t q)
    (ballot : Ballot (v.channel c) d s r q amount issue send land i close report vote)
    (next : CheckKey y d c s r' q') {j : Nat}
    (w : InspectionWindow z p chosen F y d c s q' t' pack newland j)
    (lt : q < q') (same : q%4 = q'%4) (before : issue < pack) :
    ∃ x, Clearance z p F Y x y d c s r q t send land i close report vote issue amount pack newland := by
  obtain ⟨x,only,rec0⟩ := ballotRecord fixed0 g tok ballot
  have edge := beforeReuse g.actual g.binds g.run rec0.key next same lt
  have co := orderedMasks g.actual fixed0 g.binds g.run rec0.key next same edge
  obtain ⟨_,_,ci,ce,cr,cv,_⟩ := ballot.chosenAt
  obtain ⟨_,li,ic,cr0,_⟩ := ballot.path.clocks
  have decision := ballot.decision
  have order := w.ordered
  have early := (rec0.cuts issue).mpr (by omega)
  refine ⟨x,rec0,only,ballot,⟨li,ic,cr0,decision.1,decision.2,before⟩,
    ⟨ci,ce,cr,cv⟩,ballot.resident,edge,co,⟨early.earlier.2.1,?_⟩,?_⟩
  · rw [w.physical]
    omega
  intro k
  rw [← w.physical k]
  exact ⟨fun h => h.2.1,fun live => ⟨g.past k _ _ edge live,live,edge⟩⟩

#assert_proof_axioms ballotRecord
#assert_proof_axioms clear
#print axioms clear
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
