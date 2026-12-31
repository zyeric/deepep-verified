import EVIngressLabel
import EVByteSparse
import EVByteRedirect

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 250000
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "visible0" => Definite.Joined model0 p (Exposed u fit h done)
local notation "live0" => Live model0 p
local notation "actor0" => Carrier model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "quiet0" => dormant u fit h done p
local notation "serial0" => serial u fit h done p

open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
local notation "b0" => channels u h done fit
local notation "op0" => IngressLabel.event u fit h done

/-- A native access and its original appearance in this cut are separate
    conditions. The retained read is bound to the very same ticket. -/
theorem present (p : Posting v) (H : Checks p → (model0).source.g.E)
    (k : Nat) (d c s : D) (r : Reader) (data : Bool) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    let x : (Carrier model0 p) := .inl (op0 d c s (.take r data i b))
    ((cutP (added model0 p (Join.guarded u h.cold p n) H) ((Live model0 p) k))).access x = .read ↔ (Live model0 p) k x ∧ (((Consumer.plan b0 d).chan c)).needed r s i b data :=
  _root_.W2.Mask.rd.trans
    (and_congr_right (fun _ => IngressLabel.takeReads u fit h done d c s r data i b))

theorem actualByte {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Z) (keep : Neighbors u fit h done p H k Z)
    (d c s : D) (r : Reader) (data : Bool) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx)
    (live : live0 k (.inl (op0 d c s (.take r data i b))))
    (access : (((Consumer.plan b0 d).chan c)).needed r s i b data) :
    let x : actor0 := .inl (op0 d c s (.take r data i b))
    let w : actor0 := .inl (op0 d c s (.put i b))
    ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).access x = .read ∧ ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).access w = .write ∧
    ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).address w = ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).address x ∧
    serial0 w = i.val+1 ∧ serial0 x = i.val+1 ∧
    Y.readsFrom x = w ∧ ¬Y.cause w x ∧ ¬((added model0 p (Join.guarded u h.cold p n) H)).programOrder w x ∧
    ByteTighten.Adjacent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) quiet0 serial0 w x ∧
    Z.cause w x ∧ Z.readsFrom x = w ∧ Z.readValue x = ((added model0 p (Join.guarded u h.cold p n) H)).writeValue w := by
  intro x w
  have rd : ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).access x = .read :=
    (present u fit h done p H k d c s r data i b).mpr ⟨live,access⟩
  have qr : quiet0 x := IngressLabel.unexposed u fit h done d c s (.take r data i b)
  have data0 := IngressLabel.takeLabel u fit h done d c s r data i b
  have origin : Y.readsFrom x = w := (g.actual.physicalData _).1.trans
    (congrArg Sum.inl data0.2.2.2)
  have ix : ((cutY Y (live0 k))).readsFrom x = w := origin
  have dat := ByteTighten.masked (actual u fit h done fixed0 g) (g.actual.restriction k)
  have pair := ByteTighten.sourceCover dat qr rd
  rw [ix] at pair
  have near := (exactly u fit h done fixed0 g k w x).mp pair
  have rf := ((sufficient u fit h done fixed0 g ok).2 keep).2 x rd
  have eq := rf.1.trans origin
  have no : ¬Y.cause w x := fun wrong => noTail u fit h done fixed0 g w x wrong qr
  exact ⟨rd,eq ▸ ok.rfIsWrite rd,eq ▸ ok.rfSameAddress rd,
    (IngressLabel.putLabel u fit h done d c s i b).2.2.1,data0.2.1,
    origin,no,fun edge => no (g.actual.valid.programOrderCausal edge),near,keep.2 w x near,
    eq,(ok.valueAgreement rd).trans (congrArg ((added model0 p (Join.guarded u h.cold p n) H)).writeValue eq)⟩

#assert_proof_axioms present
#assert_proof_axioms actualByte
#print axioms actualByte
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
