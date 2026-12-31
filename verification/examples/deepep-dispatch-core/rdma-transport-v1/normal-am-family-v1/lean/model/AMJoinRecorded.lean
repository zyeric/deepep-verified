import AMJoinAllGrants

/-! Fix a single grant for each wrapped reservation. Reader zero indexes the ticket even on a skip. The family of original projections is unchanged. -/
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

def Ledger (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop :=
  ∀ d c s q, q < (B.slice c).total d s → 4 ≤ q →
    ∃ y t send land i close report pack issue applyAt read request amount,
      CheckRecord z p (guarded u h.cold p n) (witness z p) F Y y d c s 0 q t send land i close report ∧
      InspectionWindow z p (witness z p) F y d c s q t pack land i ∧
      Uniform z p F Y y d c s q t send pack land issue applyAt read request amount

theorem ledger (fixed0 : OnGraph z) (g : BasisGraph z p F Y) : Ledger z p F Y := by
  intro d c s q high big
  obtain ⟨y,_,t,send,land,i,close,report,target⟩ := byReader g.actual fixed0 g.binds g.run high 0
  obtain ⟨pack,w⟩ := maskTransit g.actual fixed0 g.binds g.run target
  obtain ⟨issue,applyAt,read,request,amount,all⟩ := uniform fixed0 g target w big
  exact ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,target,w,all⟩

structure Recorded (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop extends BasisGraph z p F Y where
  obligations : Funded z p F Y
  grants : Ledger z p F Y

theorem recorded (fixed0 : OnGraph z) (g : BasisGraph z p F Y) : Recorded z p F Y :=
  ⟨g,funded fixed0 g,ledger fixed0 g⟩

theorem recorded_iff (fixed0 : OnGraph z) : Recorded z p F Y ↔ BasisGraph z p F Y :=
  ⟨fun r => r.toBasisGraph,recorded fixed0⟩

open Independent (good fits)
local notation "shared0" => Independent.payload
local notation "p0" => Posting.now good
variable {m : Nat} {h0 : Provider good m} {fin : Independent.good.Finished m}
    {z0 : Supplied Independent.payload Independent.fits h0 fin}
    

theorem recordedClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model shared0 fits h first.1
      Strength z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ H Y, Recorded z p0 H Y ∧
        ∃ a b, Repetition z p0 H Y a b ∧ ∃ x y, Settled z p0 H Y x y := by
  obtain ⟨m,h,first,strong,accepted,answer,H0,Y0,g,_,rest⟩ := paymentClient
  exact ⟨m,h,first,strong,accepted,answer,H0,Y0,recorded strong.fixed g,rest⟩

#assert_proof_axioms ledger
#assert_proof_axioms recorded
#assert_proof_axioms recorded_iff
#assert_proof_axioms recordedClient
#print axioms recordedClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
