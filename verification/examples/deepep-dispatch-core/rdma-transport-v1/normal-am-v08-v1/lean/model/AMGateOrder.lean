import AMGateInput

/-! Necessity of the gate test on the fixed graph. For a legal
clock its nonterminal part is also sufficient for every directed
comparison between the three chosen input accesses. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Issue Posting)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p : Posting v}
    {C : (Issue v → Nat) → Prop} {t : Issue v → Nat}
local notation "model0" => W2.Rise.model u fit h done

theorem gateOrderOfInput
    (finish : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n), a.clock.finish = b.clock.finish)
    (input : InputOrder u fit h done p t) : GateOrder v n t := by
  have pair {d d' : D} (a : Visit v d n) (b : Visit v d' n) (x y : Inlet)
      (edge : EveningC.SerialCut.lt (Inlet.physical a x) (Inlet.physical b y)) :
      Inlet.logical a t x ≤ Inlet.logical b t y := by
    have ord := input a b x y ((Inlet.sends_iff u fit h done p a b x y).mpr edge)
    rw [Inlet.logicalTime u p a h.cold t x,Inlet.logicalTime u p b h.cold t y] at ord
    exact ord
  refine ⟨finish,?_,?_,?_,?_,?_⟩
  · intro d d' a b lt
    exact pair a b (.landing .domain) (.landing .domain)
      (.inl (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)))
  · intro d d' a b lt
    exact pair a b (.copy .domain) (.landing .domain)
      (.inl (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)))
  · intro d d' a b lt
    exact pair a b (.posting (.domain 0)) (.landing .domain)
      (.inl (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)))
  · intro d d' a b lt
    exact pair a b (.posting (.domain 0)) (.copy .domain)
      (.inl (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)))
  intro d d' a b lt
  exact pair a b (.posting (.domain 0)) (.posting (.domain 0))
    (.inl (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)))

theorem gateOrderNeeded (main : Endpoint model0) (ok : CompleteAgreement model0 p C)
    {t : Issue v → Nat} (mt : C t) : GateOrder v n t := by
  apply gateOrderOfInput (u := u) (fit := fit) (h := h) (done := done) (p := p)
  · intro d d' a b
    exact oneFinish main ok ⟨t,mt⟩ a.endAt b.endAt
  intro d d' a b x y edge
  exact forcedStamp (onGraph main) ok edge t mt

theorem gateInput_iff (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (legal : ByRead p t) :
    GateOrder v n t ↔
      (∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n), a.clock.finish = b.clock.finish) ∧
        InputOrder u fit h done p t := by
  refine ⟨fun gate => ⟨gate.finish,?_⟩,fun pair => gateOrderOfInput pair.1 pair.2⟩
  intro d d' a b x y edge
  have lt := (Inlet.sends_iff u fit h done p a b x y).mp edge
  have ord := a.line.ordered
  have bound := b.copyLower legal
  rw [Inlet.logicalTime u p a h.cold t x,Inlet.logicalTime u p b h.cold t y]
  cases x <;> cases y <;> simp only [Inlet.physical,Inlet.logical,EveningC.SerialCut.lt] at lt ⊢
  · exact gate.landLand a b (by omega)
  · omega
  · omega
  · exact gate.copyLand a b (by omega)
  · omega
  · omega
  · exact gate.putLand a b (by omega)
  · exact gate.putCopy a b (by omega)
  exact gate.putPut a b (by omega)

#assert_proof_axioms gateOrderOfInput
#assert_proof_axioms gateOrderNeeded
#assert_proof_axioms gateInput_iff
#print axioms gateOrderNeeded
#print axioms gateInput_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
