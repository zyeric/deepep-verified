import MNFrame
import LWTimeout

/-! The same output frame holds regardless of the extra publication
requests. A completed continuation can witness an unfinished prefix;
its completion status on every retained cut transfers both ways. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 7600000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k b : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {p : Posting v} {q : Posting t}
    {X : Execution Pulse.Node Nat} {A : Execution (Event p) Nat}
    {d : D} {r : R} {f : F}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "z0" => W2.Rise.model u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "ev0" => Carrier z0 q ⊕ Pulse.Node
local notation "cal0" => WireBridge.slice z0 q
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
local notation "P0" => WireBridge.code z0 q H
local notation "Y0" => WireBridge.run z0 q H Y
local notation "cut0" => maskP P0 (cal0 k)

open EveningC.Fields (regularAt)

theorem finished (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (le : k ≤ n) : v.Finished k ↔ t.Finished k := by
  rw [← Timeout.finish_iff cold k,← Timeout.finish_iff (same.1.symm.trans cold) k]
  unfold Done
  apply forall_congr'
  intro c
  rw [Run.cut,Run.cut,(same.channel c).state le]

def Protected {E D : Type} (P : Program E D Nat) (loc : D) : Prop :=
  (¬ ∃ a, regularAt P a loc) ∧
  ∀ Z, Consistent P Z → ∀ a, P.access a = .read → P.address a = loc →
    P.initializes (Z.readsFrom a) ∧ Z.readValue a = P.writeValue (Z.readsFrom a) ∧
      ∀ prior, (∀ w, P.initializes w → P.address w = loc → P.writeValue w = prior) →
        Z.readValue a = prior

theorem protect {E D : Type} {P : Program E D Nat} {loc : D}
    (absent : ¬ ∃ a, regularAt P a loc) : Protected P loc :=
  ⟨absent,fun _ ok _ rd eq => preservation absent ok rd eq⟩

def Region (v : Pair.Trace B) (n : Nat) (q : Posting t) (H : Checks q → (z0).source.g.E) :=
  ∀ J, ∀ k d r j f,
    let P := maskP (Receipt.code (WireBridge.code z0 q H) J)
      (Receipt.cut (WireBridge.slice z0 q) J k)
    let loc : ((z0).source.g.A ⊕ (D × Word)) ⊕ Receipt.Index J := Sum.inl (Sum.inl (((z0).source.m d).addr (.output r j f)))
    (∀ a b, regularAt P a loc → regularAt P b loc → a = b) ∧
    (k ≤ n → ((∃ a, regularAt P a loc) ↔ Produced v k d r j) ∧
      (¬ Produced v k d r j → Protected P loc)) ∧
    (hits B d r 0 + hits B d r 1 ≤ j → Protected P loc) ∧
    (m ≤ k → ((∃ a, regularAt P a loc) ↔ j < hits B d r 0 + hits B d r 1))

theorem region (fixed0 : OnGraph z0) (same : Viability.PairedSame v t n) :
    Region u fit h done v n q H := by
  intro J k d r j f P loc
  refine ⟨fun _ _ => uniqueWrite u fit h done fixed0,?_,?_,complete u fit h done fixed0⟩
  · intro le
    have iff0 : (∃ a, regularAt P a loc) ↔ Produced v k d r j :=
      support u fit h done fixed0 same le
    exact ⟨iff0,fun no => protect (fun seen => no (iff0.mp seen))⟩
  intro out
  apply protect
  rintro ⟨a,wa⟩
  exact Nat.not_lt_of_ge out (limit u fit h done fixed0 wa)

#assert_proof_axioms finished
#assert_proof_axioms protect
#assert_proof_axioms region
#print axioms region
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
