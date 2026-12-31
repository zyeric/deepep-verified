import AMReuse

/-! An arbitrary pair of adjacent generations and an arbitrary posting
policy. The future-read failure interval is exact. The stale read passes
all consistency checks and has an exact causal calendar. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
open CommVerify.DeepEP.Normal (XWord)
open CommVerify.EventGraph (Execution)
open EveningC.SerialCut (Schedule)
open _root_.W2.Stream (Posting Event Place Ended date active byCut)
open _root_.W2.Mask (Backed Family)
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
variable {B : Launch} {v : Pair.Trace B}

structure Errors (p : Posting v) (e f : Ended v) (w : XWord)
    (s : EveningC.SerialCut.Schedule (Event p) Place) (Y Z : Execution (Event p) Nat) : Prop where
  order : p.tick e.issue < e.last ∧ e.last < p.tick f.issue ∧ p.tick f.issue < f.last
  future : Changed s (getPeer p e w) (putPeer p f w) (getPeer p e w)
    (putPeer p e w) (putPeer p f w) Y
  stale : Changed s (putPeer p f w) (getPeer p f w) (getPeer p f w)
    (putPeer p f w) (putPeer p e w) Z
  window : ∀ k, ValidCut s (getPeer p e w) (putPeer p f w) Y k ↔
    (e.last < k → p.tick f.issue < k)
  missed : ¬ Backed (without s (getPeer p e w) (putPeer p f w)) Y (byCut s (e.last+1))
  invalid : ¬ ValidCut s (getPeer p e w) (putPeer p f w) Y (e.last+1)
  valid : ∀ k, ValidCut s (putPeer p f w) (getPeer p f w) Z k
  family : Family (maskP (without s (putPeer p f w) (getPeer p f w)) (active s))
    (maskX Z (active s)) (date s) (byCut s)

theorem errors (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (e f : Ended v) (owner : e.issue.owner = f.issue.owner)
    (gap : e.issue.j + 4 = f.issue.j) (w : XWord) :
    let s := _root_.W2.Stream.trace u.bytes cold p
    ∃ Y Z, Errors p e f w s Y Z := by
  let s := _root_.W2.Stream.trace u.bytes cold p
  let Y := replace s (getPeer p e w) (putPeer p f w) (getPeer p e w) (putPeer p f w)
  let Z := replace s (putPeer p f w) (getPeer p f w) (getPeer p f w) (putPeer p e w)
  have span := _root_.W2.Stream.spans u.bytes cold p
  have pair := consecutive u cold p e f owner gap w
  have left : Changed s (getPeer p e w) (putPeer p f w) (getPeer p e w)
      (putPeer p e w) (putPeer p f w) Y := pair.future span
  have right : Changed s (putPeer p f w) (getPeer p f w) (getPeer p f w)
      (putPeer p f w) (putPeer p e w) Z := pair.stale span
  have cross : e.last < p.tick f.issue :=
    Nat.lt_of_lt_of_le (e.reuse f.issue owner (by omega) (by omega)) (p.lower _ (p.mature f).1)
  have first := dates u cold p e w
  have second := dates u cold p f w
  have window := left.atTimes span first.1 second.2
  have fail : ¬ ValidCut s (getPeer p e w) (putPeer p f w) Y (e.last+1) :=
    fun check => Nat.not_lt_of_ge cross ((window _).mp check (Nat.lt_succ_self _))
  have good (k) : ValidCut s (putPeer p f w) (getPeer p f w) Z k :=
    (right.atTimes span second.1 first.2 k).mpr fun late =>
      Nat.lt_trans (p.prior e) (Nat.lt_trans cross (Nat.lt_trans (p.prior f) late))
  have ref := _root_.W2.Stream.family span
  refine ⟨Y,Z,⟨p.prior e,cross,p.prior f⟩,left,right,window,
    fun backed => fail ((_root_.W2.Mask.exactRestriction left.good).mpr backed),fail,good,
    ⟨ref.exactAt,ref.grows,right.closed,?_⟩⟩
  intro k
  have nest := _root_.W2.Mask.nested (without s (putPeer p f w) (getPeer p f w)) Z
    (s := byCut s k) (t := active s) (fun _ h => h.1)
  rw [nest.1,nest.2]
  exact good k

#assert_proof_axioms errors
#print axioms errors
end Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
