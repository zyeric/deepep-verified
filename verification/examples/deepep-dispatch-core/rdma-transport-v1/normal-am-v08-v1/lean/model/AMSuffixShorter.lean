import AMSuffixTransfers

/-! The actual target Y is unchanged at all shorter cuts. The
stronger GraphLift also asks for a biconditional about the full
calendar of Y. The cut zero detects that extra requirement. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue byCut)
open Cross (Match SamePrefix)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i j : Event q} {a b : Event p}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
    {C : (Issue w → Nat) → Prop}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "base" => steps u h.cold q
local notation "prog" => ordered (program new) base
local notation "rel" => edges u cold h.cold n q X
local notation "small" => minimal u cold h.cold n q X
local notation "maskX" => _root_.W2.Mask.execution

variable {k : Nat} {R : Event p → Event p → Prop}
local notation "maskP" => _root_.W2.Mask.program
local notation "orig" => ordered (program old) R
local notation "frag" => maskP orig (byCut old k)

open Cross (InOrder)
open _root_.W2.Mask (rd)

theorem expandCut (le : k ≤ n) (on0 : byCut old k a) : byCut old n a :=
  ⟨on0.1,Nat.lt_of_lt_of_le on0.2 (Nat.mul_le_mul_left 2 le)⟩

theorem expandMatch {init : w.state 0 = Pair.initial B} (le : k ≤ n)
    (hit : Match u cold init k a i) : Match u cold init n a i :=
  ⟨expandCut le hit.left,expandCut le hit.right,hit.data⟩

theorem shorten {init : w.state 0 = Pair.initial B} (le : k ≤ n)
    (data : SamePrefix u cold init n X Y)
    (ok : Consistent (ordered (program (_root_.W2.Stream.trace u.bytes init q))
      (steps u init q)) Y) : SamePrefix u cold init k X Y := by
  refine ⟨fun _ lt => data.records _ (Nat.le_trans lt le),?_,?_,?_,?_⟩
  · intro a live
    obtain ⟨i,hit⟩ := data.forward a (expandCut le live)
    exact ⟨i,live,(hit.stamp k).mp live,hit.data⟩
  · intro i live
    obtain ⟨a,hit⟩ := data.backward i (expandCut le live)
    exact ⟨a,(hit.stamp k).mpr live,live,hit.data⟩
  · intro a i l read
    obtain ⟨src,val⟩ := data.reads a i (expandMatch le l)
      (rd.mpr ⟨expandCut le l.left,(rd.mp read).2⟩)
    have before := (FieldOrder.run u init q ok).1.backed k i l.right
      (l.access.symm.trans (rd.mp read).2)
    exact ⟨⟨(src.stamp k).mpr before,before,src.data⟩,val⟩
  exact fun _ _ _ _ l r => data.relations _ _ _ _ (expandMatch le l) (expandMatch le r)

theorem Possible.earlier (yes : Possible z n cold q X) (le : k ≤ n) :
    Possible z k cold q X := by
  obtain ⟨Y,data,ok,fwd⟩ := yes
  exact ⟨Y,shorten le data ok,ok,fwd⟩

theorem acrossCuts (given : GraphLift z n cold X Y) :
    (∀ k, k ≤ n → GraphLift z k cold X Y) ↔ InOrder u cold n X := by
  constructor
  · intro all
    have zero : InOrder u cold 0 X := by
      intro _ _ l _ _
      exact (Nat.not_lt_zero _ l.2).elim
    exact given.original.calendar.mp ((all 0 (Nat.zero_le _)).original.calendar.mpr zero)
  intro order k le
  have pair := given.original
  have here : InOrder u cold k X := fun _ _ l r edge =>
    order _ _ (expandCut le l) (expandCut le r) edge
  refine Lift.withGraph ?_ given.fixed
  exact ⟨shorten le pair.original pair.run.valid,pair.run,pair.results,pair.full,pair.host,pair.stages,
    ⟨fun _ => here,fun _ => pair.calendar.mpr order⟩,
    fun d lt => pair.cells d (Nat.le_trans lt le)⟩

theorem witnessed_iff (given : GraphLift z n cold X Y) :
    (∃ Z : Execution (Event q) Nat, Channel.Joint z q C Z ∧
      ∀ k, k ≤ n → SamePrefix u cold h.cold k X Z) ↔ Test z n cold q X C := by
  constructor
  · rintro ⟨_,joint,all⟩
    exact required (all n (Nat.le_refl _)) joint
  intro test
  have pair := (rebuild given).original
  exact ⟨_,enough given test,fun _ le => shorten le pair.original pair.run.valid⟩

theorem simultaneous_iff (given : GraphLift z n cold X Y) :
    (∃ Z : Execution (Event q) Nat, Channel.Joint z q C Z ∧
      ∀ k, k ≤ n → GraphLift z k cold X Z) ↔ Test z n cold q X C ∧ InOrder u cold n X := by
  constructor
  · rintro ⟨_,joint,all⟩
    have pair := all n (Nat.le_refl _)
    exact ⟨required pair.original.original joint,(acrossCuts pair).mp all⟩
  rintro ⟨test,order⟩
  exact ⟨_,enough given test,(acrossCuts (rebuild given)).mpr order⟩

#assert_proof_axioms expandCut
#assert_proof_axioms expandMatch
#assert_proof_axioms shorten
#assert_proof_axioms Possible.earlier
#assert_proof_axioms acrossCuts
#assert_proof_axioms witnessed_iff
#assert_proof_axioms simultaneous_iff
#print axioms witnessed_iff
#print axioms simultaneous_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
