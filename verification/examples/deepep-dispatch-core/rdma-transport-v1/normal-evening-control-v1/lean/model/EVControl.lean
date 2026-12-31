import EVPulse
import EVMix
import EVDomain
import EVCreditBirth

/-! Admission for a single native prefix. A credit sample paired with
its receipt has an exact dynamic RF event, even with a lagging cache. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
open CommVerify.EventGraph (Program Execution Consistent)
open Q1.Progress.Evening (AtRead Backed)
open N9.CoordinatorWindow.Projected (activeLane)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
variable {B : Launch} {v : Pair.Trace B} {n k i j : Nat} {c d : D} {w : Word} {l : L}
    {s : S} {t pack issue applyAt read request amount : Nat}

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "P" => code v n
local notation "X" => run v n
local notation "V" => live v n

theorem early (ok : Backed v n) (r : Node) (h : (P).access r = .read) :
    ∃ k, V k ((X).readsFrom r) ∧ ¬ V k r := by
  have a := backed ok (rd.mp h)
  exact ⟨clock (source v r),⟨Nat.le_refl _,.inl a.1⟩,fun l => Nat.not_le.mpr a.2.2.2 l.1⟩

theorem coEarly (a b : Node) (co : (X).coherence a b) :
    ∃ k, V k a ∧ ¬ V k b :=
  ⟨clock a,⟨Nat.le_refl _,.inl co.1⟩,fun l => Nat.not_le.mpr co.2.2.2 l.1⟩

theorem atCut (ok : Backed v n) (k : Nat) :
    _root_.W2.Mask.Backed P X (V k) := by
  intro r seen sample
  have b := backed ok (rd.mp sample)
  exact ⟨Nat.le_trans (Nat.le_of_lt b.2.2.2) seen.1,.inl b.1⟩

theorem cut (ok : Backed v n) (k : Nat) :
    Consistent (maskP P (V k)) (maskX X (V k)) :=
  (_root_.W2.Mask.exactRestriction (valid ok)).mpr (atCut ok k)

theorem cutRead :
    (maskP P (V k)).access (.get c w i l) = .read ↔
      i < k ∧ i < n ∧ AtRead (v.channel c) i w l := by
  rw [_root_.W2.Mask.rd,rd]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,.inr a.2⟩,a.2⟩⟩

theorem cutWrite :
    (maskP P (V k)).access (.put c w j) = .write ↔
      j ≤ k ∧ Writes v n (.put c w j) := by
  rw [_root_.W2.Mask.wr,wr]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,.inl a.2⟩,a.2⟩⟩

variable {A D0 : Type} {G : Program A D0 Nat} {Y : Execution A Nat}
    {U : Nat → A → Prop} {f : A → Node → Prop} {g : Node → A → Prop}

theorem fuse (ok : Backed v n) (left : Consistent G Y)
    (past : ∀ k, _root_.W2.Mask.Past Y (U k))
    (prior : ∀ k, _root_.W2.Mask.Backed G Y (U k))
    (publish : ∀ a w, f a w → Writes v n w ∧ ∀ k, V k w → U k a)
    (observe : ∀ r b, g r b → Reads v n r ∧ ∀ k, U k b → V k r)
    (returns : ∀ a w r b, f a w → source v r = w → g r b → Y.cause a b) :
    Fuse.Laws G Y P X f g U V :=
  ⟨left,valid ok,fun _ _ => and_congr rd.symm Iff.rfl,past,prior,atCut ok,
    early ok,coEarly,fun a w x => ⟨wr.mpr (publish a w x).1,(publish a w x).2⟩,
    fun r b x => ⟨rd.mpr (observe r b x).1,(observe r b x).2⟩,returns⟩

/-- A single actual request binds the applied version and every cut seeing that request.
Before the read there is no such causal edge, even when the grant has already applied. -/
theorem credit (ok : Backed v n)
    (bill : Native.Joint.Receipt (v.channel c) d s t pack issue applyAt read request amount)
    (lt : read < n) :
    let a := Node.put c (.credit d s) (applyAt+1)
    let r := Node.get c (.credit d s) read (activeLane d)
    CreditBirth v c d s t pack issue applyAt read amount ∧
    (P).access r = .read ∧ (P).access a = .write ∧
    (X).readsFrom r = a ∧ (X).readValue r = amount ∧ (P).writeValue a = amount ∧
    (P).release a ∧ (P).acquire r ∧ (P).scopeCompatible a r ∧ (X).cause a r ∧
    ∀ k, (maskX X (V k)).cause a r ↔ read < k := by
  intro a r
  have b := receiptCreditBirth bill ok lt
  have get : Reads v n r := ⟨lt,b.asked⟩
  have rf : source v r = a := source_iff.mpr b.birth
  have put : Writes v n a := rf ▸ (backed ok get).1
  refine ⟨b,rd.mpr get,wr.mpr put,rf,b.amountValue.symm,b.birth.value.trans b.amountValue.symm,
    put,get,rfl,⟨get,rf⟩,?_⟩
  intro k
  exact ⟨fun p => p.2.1.1,fun le =>
    ⟨⟨Nat.le_trans b.birth.earlier (Nat.le_of_lt le),.inl put⟩,⟨le,.inr get⟩,get,rf⟩⟩

#assert_proof_axioms early
#assert_proof_axioms coEarly
#assert_proof_axioms atCut
#assert_proof_axioms cut
#assert_proof_axioms cutRead
#assert_proof_axioms cutWrite
#assert_proof_axioms fuse
#assert_proof_axioms credit
#print axioms credit
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
