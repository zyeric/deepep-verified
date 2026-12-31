import AMJoinLedger

/-! The same credit grant pays for a skip and a real read, even when the two generations return equal mask values. -/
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


open Independent (good fits)
local notation "shared0" => Independent.payload
local notation "p0" => Posting.now good
variable {m : Nat} {h0 : Provider good m} {fin : Independent.good.Finished m}
    {z0 : Supplied Independent.payload Independent.fits h0 fin}
    {q : Posting good} {H : Checks q → z0.source.g.E} {Y : Execution (Carrier z0 q) Nat}
    {x y : Checks q}

structure Settled (z : Supplied Independent.payload Independent.fits h0 fin)
    (q : Posting good) (H : Checks q → z.source.g.E) (Y : Execution (Carrier z q) Nat)
    (x y : Checks q) : Prop where
  aliasing : MaskWrap z q H Y x y
  together :
    ∃ t' pack newland issue applyAt read request amount b,
      Payer z q H Y y 0 1 0 4 t' pack newland issue applyAt read request amount b ∧
      ∃ t send land i close report vote i' close' report' vote' x',
        Paid z q H Y x y b 1 0 0 0 t send land i close report vote issue amount pack newland ∧
        Paid z q H Y x' y b 1 0 1 0 t send land i' close' report' vote' issue amount pack newland ∧
        x ≠ x' ∧ i ≠ i' ∧ Y.readsFrom (.inr x) = Y.readsFrom (.inr x') ∧
        Native.Skips (Independent.good.channel 1) 0 0 0 close 0 ∧
        NoCopy good 0 1 0 0 0 i ∧
        ∃ a : Visit good 0 m,
          SameControls a 1 0 1 0 t send land i' close' ∧ probe a q = x' ∧
          Discharged z q H Y a b close' issue newland

theorem settled (fixed0 : OnGraph z0) (g : BasisGraph z0 q H Y) (again : MaskWrap z0 q H Y x y) :
    Settled z0 q H Y x y := by
  obtain ⟨t',send',land',check0,e,z1,rec0,_⟩ := again.newer.pair
  obtain ⟨pack,_,issue,applyAt,read,request,amount,b,bill⟩ :=
    funded fixed0 g _ _ _ _ _ _ _ _ _ _ _ _ rec0 (by decide)
  obtain ⟨t,_,_,_,send,land,_,all⟩ := bill.readers 0 (by decide) rfl
  obtain ⟨i,close,report,vote,o,left⟩ := all 0
  obtain ⟨i',close',report',vote',x',right⟩ := all 1
  have eq := left.row.unique x again.older.key
  subst o
  obtain ⟨_,rf,_,val⟩ := readersAgree g.actual fixed0 g.binds g.run again.older.key right.row.record.key
  obtain ⟨_,_,_,nx,ni⟩ := left.row.record.transport right.row.record
  have diff : (0 : R) ≠ 1 := by decide
  refine ⟨again,t',pack,land',issue,applyAt,read,request,amount,b,bill,t,send,land,i,close,
    report,vote,i',close',report',vote',x',left,right,fun a => diff (nx.mp a),
    fun a => diff (ni.mp a),rf,?_⟩
  rcases left.choice with ⟨_,sk,no,_⟩|⟨bad,_⟩
  · refine ⟨sk,no,?_⟩
    rcases right.choice with ⟨bad,_⟩|⟨_,yes⟩
    · rw [← val,again.older.value] at bad
      exact False.elim ((by decide : (2 : Nat).testBit (1 : R).val ≠ false) bad)
    exact yes
  rw [again.older.value] at bad
  exact False.elim ((by decide : (2 : Nat).testBit (0 : R).val ≠ true) bad)

theorem paymentClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model shared0 fits h first.1
      Strength z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ H Y, BasisGraph z p0 H Y ∧ Funded z p0 H Y ∧
        ∃ a b, Repetition z p0 H Y a b ∧ ∃ x y, Settled z p0 H Y x y := by
  obtain ⟨m,h,first,strong,accepted,answer,H,Y,g,a,b,both,_⟩ := populated
  obtain ⟨x,y,again,_⟩ := both.skipped
  exact ⟨m,h,first,strong,accepted,answer,H,Y,g,funded strong.fixed g,
    a,b,both,x,y,settled strong.fixed g again⟩

#assert_proof_axioms settled
#assert_proof_axioms paymentClient
#print axioms paymentClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
