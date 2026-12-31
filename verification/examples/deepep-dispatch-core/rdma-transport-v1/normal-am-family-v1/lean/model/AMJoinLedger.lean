import AMJoinPayer

/-! Every wrapped ticket in every realization has a covering actual payment. The graph is fixed before any such request. -/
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

def Funded (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop :=
  ∀ y d c s r q t send land i close report,
    CheckRecord z p (guarded u h.cold p n) (witness z p) F Y
      y d c s r q t send land i close report → 4 ≤ q →
    ∃ pack, InspectionWindow z p (witness z p) F y d c s q t pack land i ∧
      ∃ issue applyAt read request amount b,
        Payer z p F Y y d c s q t pack land issue applyAt read request amount b

theorem funded (fixed0 : OnGraph z) (g : BasisGraph z p F Y) : Funded z p F Y := by
  intro y d c s r q t send land i close report rec0 big
  obtain ⟨pack,w⟩ := maskTransit g.actual fixed0 g.binds g.run rec0
  exact ⟨pack,w,payer fixed0 g rec0 w big⟩

theorem allPayments (s : Strength z) :
    ∃ H Y, BasisGraph z (Posting.now v) H Y ∧ Funded z (Posting.now v) H Y := by
  obtain ⟨H,Y,g⟩ := fixedFirst s
  exact ⟨H,Y,g,funded s.fixed g⟩

theorem paymentsOfMinimal (m : Minimal u fit v n) :
    ∃ h : Provider v n, ∃ first : First v n,
      let z := W2.Rise.model u fit h first.1
      Strength z ∧ ∃ H Y, BasisGraph z (Posting.now v) H Y ∧ Funded z (Posting.now v) H Y := by
  obtain ⟨h,first,strong,⟨H,Y,g⟩,_⟩ := m
  exact ⟨h,first,strong,H,Y,g,funded strong.fixed g⟩

theorem actualPayments (u : DLayout.SharedInput B) (size : Within B) :
    let w := Native.Joint.Execute.actual B
    ∃ m, ∃ h : Provider w m, ∃ first : First w m,
      let z := W2.Rise.model u size.fits h first.1
      Strength z ∧ ∃ H Y, BasisGraph z (Posting.now w) H Y ∧ Funded z (Posting.now w) H Y := by
  obtain ⟨m,win⟩ := ((endToEndMinimal u).2.2 size).1
  exact ⟨m,paymentsOfMinimal win⟩

#assert_proof_axioms funded
#assert_proof_axioms allPayments
#assert_proof_axioms paymentsOfMinimal
#assert_proof_axioms actualPayments
#print axioms actualPayments
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
