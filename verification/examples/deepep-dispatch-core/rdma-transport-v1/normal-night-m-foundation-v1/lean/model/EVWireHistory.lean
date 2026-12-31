import EVWireCut

/-! Distinguish consistency at every prefix from preserving the initial
segment of a per-address write order. The latter is exactly what fixes
the chronological control order in the masked model. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Pulse (Node)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {T : Execution (Carrier z p ⊕ Node) Nat}

local notation "mp0" => _root_.W2.Mask.program
local notation "mx0" => _root_.W2.Mask.execution
local notation "cutP" => mp0 (code z p H) (slice z p k)
local notation "wordX" => mx0 (Pulse.run v n) (Pulse.live v n k)

def Stable {A : Type} (v : Pair.Trace B) (n k : Nat) (T : Execution (A ⊕ Node) Nat) :=
  ∀ i, i ≤ k → ∀ a b, T.coherence (.inr a) (.inr b) →
    Pulse.live v n i b → Pulse.live v n i a

private theorem pieces (ok : Consistent cutP T) {a b : Node}
    (co : T.coherence (.inr a) (.inr b)) :
    Pulse.live v n k a ∧ Pulse.live v n k b ∧
      Pulse.Writes v n a ∧ Pulse.Writes v n b ∧ Pulse.key a = Pulse.key b := by
  obtain ⟨wa,wb,loc⟩ := ok.coherenceTyped co
  obtain ⟨la,typedA⟩ := _root_.W2.Mask.wr.mp wa
  obtain ⟨lb,typedB⟩ := _root_.W2.Mask.wr.mp wb
  exact ⟨la,lb,Pulse.wr.mp typedA,Pulse.wr.mp typedB,Sum.inr.inj loc⟩

theorem stable_iff (ok : Consistent cutP T) :
    Stable v n k T ↔
      ∀ a b, T.coherence (.inr a) (.inr b) ↔ (wordX).coherence a b := by
  constructor
  · intro stable a b
    constructor
    · intro edge
      obtain ⟨la,lb,wa,wb,loc⟩ := pieces ok edge
      have le := (stable (Pulse.clock b) lb.1 a b edge ⟨Nat.le_refl _,.inl wb⟩).1
      have ne : Pulse.clock a ≠ Pulse.clock b := by
        intro same
        have eq := Pulse.writerKey wa wb loc same
        subst b
        exact ok.coherenceIrrefl _ edge
      exact ⟨la,lb,wa,wb,loc,Nat.lt_of_le_of_ne le ne⟩
    rintro ⟨la,lb,wa,wb,loc,lt⟩
    have wrA : (cutP).access (.inr a) = .write := _root_.W2.Mask.wr.mpr ⟨la,Pulse.wr.mpr wa⟩
    have wrB : (cutP).access (.inr b) = .write := _root_.W2.Mask.wr.mpr ⟨lb,Pulse.wr.mpr wb⟩
    have ne : (Sum.inr a : Carrier z p ⊕ Node) ≠ .inr b :=
      fun e => Nat.ne_of_lt lt (congrArg Pulse.clock (Sum.inr.inj e))
    apply (ok.coherenceTotal wrA wrB (congrArg Sum.inr loc) ne).resolve_right
    intro reverse
    exact Nat.not_le_of_lt lt
      (stable (Pulse.clock a) la.1 b a reverse ⟨Nat.le_refl _,.inl wa⟩).1
  intro same i _ a b co live
  obtain ⟨_,_,wa,_,_,lt⟩ := (same a b).mp co
  exact ⟨Nat.le_trans (Nat.le_of_lt lt) live.1,.inl wa⟩

#assert_proof_axioms pieces
#assert_proof_axioms stable_iff
#print axioms stable_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
