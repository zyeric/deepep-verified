import NWPosting
import EVWireHistory

/-! On the projected mixed program, check only adjacent positive strict
writers. Initialization is already mandated by the memory model. No
ordering is requested between different words or different channels. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open EveningC (Read)
open Pulse (Node Writes Reads clock key source)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {T : Execution (Carrier z p ⊕ Node) Nat} {X : Execution Node Nat} {a b r : Node}

local notation "cutP" => _root_.W2.Mask.program (code z p H) (slice z p k)
local notation "part" x:arg i:arg => _root_.W2.Mask.execution x (slice z p i)
local notation "prog" i:arg => _root_.W2.Mask.program (code z p H) (slice z p i)

def Unswapped {A : Type} (v : Pair.Trace B) (n k : Nat) (Z : Execution (A ⊕ Node) Nat) :=
  ∀ a b, Poll.Adjacent v n a b → clock b ≤ k → ¬ Z.coherence (.inr b) (.inr a)

theorem adjacentCo (ok : Consistent cutP T) (h0 : Unswapped v n k T)
    (adj : Poll.Adjacent v n a b) (seen : clock b ≤ k) :
    T.coherence (.inr a) (.inr b) := by
  have blocked := h0 _ _ adj seen
  obtain ⟨wa,wb,loc,_,lt,_⟩ := adj
  have x : (cutP).access (.inr a) = .write :=
    _root_.W2.Mask.wr.mpr ⟨⟨Nat.le_trans (Nat.le_of_lt lt) seen,.inl wa⟩,Pulse.wr.mpr wa⟩
  have y : (cutP).access (.inr b) = .write :=
    _root_.W2.Mask.wr.mpr ⟨⟨seen,.inl wb⟩,Pulse.wr.mpr wb⟩
  have ne : (Sum.inr a : Carrier z p ⊕ Node) ≠ .inr b :=
    fun e => Nat.ne_of_lt lt (congrArg clock (Sum.inr.inj e))
  exact (ok.coherenceTotal x y (congrArg Sum.inr loc) ne).resolve_right blocked

theorem sequential (ok : Consistent cutP T) (h0 : Unswapped v n k T)
    (wa : Writes v n a) (wb : Writes v n b) (loc : key a = key b)
    (lt : clock a < clock b) (seen : clock b ≤ k) :
    T.coherence (.inr a) (.inr b) := by
  by_cases init : clock a = 0
  · have la : Pulse.live v n k a := ⟨Nat.le_trans (Nat.le_of_lt lt) seen,.inl wa⟩
    have lb : Pulse.live v n k b := ⟨seen,.inl wb⟩
    exact ok.initializationCoherent (_root_.W2.Mask.wr.mpr ⟨la,Pulse.wr.mpr wa⟩)
      (_root_.W2.Mask.wr.mpr ⟨lb,Pulse.wr.mpr wb⟩) (congrArg Sum.inr loc) ⟨la,init⟩
      (fun bad => Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) bad.2)
  suffices go : ∀ d : Nat, ∀ x y, Writes v n x → Writes v n y → key x = key y →
      0 < clock x → clock x < clock y → clock y ≤ k → clock y - clock x = d →
      T.coherence (.inr x) (.inr y)
    from go _ _ _ wa wb loc (Nat.pos_of_ne_zero init) lt seen rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x y wx wy addr positive step le dist
    by_cases has : ∃ m, Writes v n m ∧ key x = key m ∧ clock x < clock m ∧ clock m < clock y
    · obtain ⟨m,wm,tag,lo,hi⟩ := has
      exact ok.coherenceTrans
        (ih (clock m - clock x) (by omega) x m wx wm tag positive lo
          (Nat.le_trans (Nat.le_of_lt hi) le) rfl)
        (ih (clock y - clock m) (by omega) m y wm wy (tag.symm.trans addr)
          (Nat.lt_trans positive lo) hi le rfl)
    exact adjacentCo ok h0 ⟨wx,wy,addr,positive,step,has⟩ le

theorem unswapped_iff (ok : Consistent cutP T) :
    Unswapped v n k T ↔ Stable v n k T := by
  constructor
  · intro h0 i _ x y co visible
    obtain ⟨wa,wb,loc⟩ := ok.coherenceTyped co
    obtain ⟨lx,ax⟩ := _root_.W2.Mask.wr.mp wa
    have wx : Writes v n x := Pulse.wr.mp ax
    have wy : Writes v n y := Pulse.wr.mp (_root_.W2.Mask.wr.mp wb).2
    have le : clock x ≤ clock y := by
      apply Nat.le_of_not_gt
      intro gt
      exact ok.coherenceIrrefl _ (ok.coherenceTrans co
        (sequential ok h0 wy wx (Sum.inr.inj loc).symm gt lx.1))
    exact ⟨Nat.le_trans le visible.1,.inl wx⟩
  intro stable a b adj _ rev
  have lt := ((stable_iff ok).mp stable b a).mp rev
  exact Nat.not_lt_of_ge (Nat.le_of_lt adj.2.2.2.2.1) lt.2.2.2.2.2

theorem issuedStable (ok : Consistent cutP T)
    (issue : ∀ a b, Poll.Adjacent v n a b → clock b ≤ k → T.cause (.inr a) (.inr b)) :
    Stable v n k T := by
  apply (unswapped_iff ok).mp
  intro a b adj seen rev
  obtain ⟨right,left,loc⟩ := ok.coherenceTyped rev
  exact ok.coherenceIrrefl _ (ok.coherenceTrans rev
    (ok.causalWritesCoherent left right loc.symm (issue _ _ adj seen)))

#assert_proof_axioms adjacentCo
#assert_proof_axioms sequential
#assert_proof_axioms unswapped_iff
#assert_proof_axioms issuedStable
#print axioms unswapped_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
