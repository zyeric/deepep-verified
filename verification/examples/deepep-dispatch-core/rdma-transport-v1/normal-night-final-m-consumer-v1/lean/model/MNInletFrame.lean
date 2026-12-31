import MNFrameRule
import NTSupport

/-! An address-based ingress frame on the actual enlarged program.
It is independent of the choice of notifications and of any
candidate read table. The excluded events are regular writes only. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open EveningC.Fields (regularAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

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

def Inlet (v : Pair.Trace B) (n : Nat) (q : Posting t) (H : Checks q → (z0).source.g.E) :=
  let P := WireBridge.code z0 q H
  let U := WireBridge.slice z0 q
  ∀ k, k ≤ n →
    ByteFace.Open.Footprint u fit h done v k q H ∧
    ∀ J, ∀ a, ByteFace.mixedQuiet u fit h done q a →
      let G := maskP (Receipt.code P J) (Receipt.cut U J k)
      let loc := P.address a
      let target := ∃ e, ByteFace.Open.Written u fit h done v k q e ∧ P.address e = loc
      ((∃ b, regularAt G b (.inl loc)) ↔ target) ∧
        (¬target → Protected G (.inl loc))

theorem inlet (g : Resolved z0 q H Y) (same : Viability.PairedSame v t n) :
    Inlet u fit h done v n q H := by
  unfold Inlet
  intro P U k le
  have start := same.1.trans h.cold
  have inv := ByteFace.Open.inventory u fit h done g.recorded same start le
  have support0 := ByteFace.Open.footprint u fit h done inv same start le
  have data := ByteFace.mixedData u fit h done g.strength.fixed g.recorded
  refine ⟨support0,?_⟩
  intro J a silent G loc target
  have eqv : (∃ b, regularAt G b (.inl loc)) ↔ target := by
    constructor
    · rintro ⟨b,wr⟩
      obtain ⟨e,_,write,reg,addr⟩ := (original P U k J b loc).mp wr
      have quiet := (data.closed e a addr).mpr silent
      have live := (_root_.W2.Mask.wr.mp write).1
      exact ⟨e,(support0 e quiet).1.mp ⟨write,fun init => reg ⟨live,init⟩⟩,addr⟩
    rintro ⟨e,actual,addr⟩
    have quiet := (data.closed e a addr).mpr silent
    obtain ⟨write,reg⟩ := (support0 e quiet).1.mpr actual
    exact ⟨.inl e,(original P U k J (.inl e) loc).mpr
      ⟨e,rfl,write,fun init => reg init.2,addr⟩⟩
  exact ⟨eqv,fun no => protect fun yes => no (eqv.mp yes)⟩

#assert_proof_axioms inlet
#print axioms inlet
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
