import NWArmed
import NWMerge

/-! Export to a second client on the identical posting, schedules and
original program. Its extra relation is unrestricted. A joint witness
still needs to be realized when that relation is instantiated. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open Pulse (Node)
open WireBridge (Observed slice)
open EveningC (Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "base0" => Carrier model0 p ⊕ Node
local notation "sub0" => _root_.W2.Mask.execution
local notation "cut0" => _root_.W2.Mask.program

variable {X : Execution Node Nat}
local notation "origin" argH:arg => WireBridge.code model0 p argH
local notation "times" => slice model0 p
local notation "plan0" argH:arg => requests u fit h done p argH X
local notation "strong0" argH:arg => Receipt.code (origin argH) (plan0 argH)
local notation "date0" argH:arg => Receipt.cut times (plan0 argH)
local notation "ref0" argH:arg argY:arg => WireBridge.run model0 p argH argY
local notation "clip" t:arg i:arg => sub0 t (times i)

local notation "need0" argH:arg => allRequests u fit h done p argH X
local notation "armed0" argH:arg => Receipt.code (origin argH) (need0 argH)
local notation "when0" argH:arg => Receipt.cut times (need0 argH)

local notation "joint0" argH:arg argR:arg => Receipt.union (need0 argH) argR

theorem pairedCuts
    {H : Checks p → (model0).source.g.E} {R : base0 → base0 → Prop} {V : Execution (Receipt.Event (joint0 H R)) Nat}
    (log : Poll.Tape v n X)
    (s : Receipt.Series (Receipt.code (origin H) (joint0 H R)) V (Receipt.cut times (joint0 H R)))
    (cap : WireBridge.Window v n X (Fuse.dataPart V)) :
    Receipt.Series (origin H) (Fuse.dataPart V) times ∧
    Receipt.Bound R (Fuse.dataPart V) ∧
    ∀ k, Consistent (cut0 (origin H) (times k)) (clip (Fuse.dataPart V) k) ∧
      Observed v n k (clip (Fuse.dataPart V) k) ∧
      Enforces u fit h done p H k (Fuse.dataPart (clip (Fuse.dataPart V) k)) ∧
      WireBridge.Stable v n k (clip (Fuse.dataPart V) k) ∧
      Signals v n k (clip (Fuse.dataPart V) k) := by
  obtain ⟨old,left,right⟩ := Receipt.split s
  have reads := (armedReads u fit h done log left).mp cap
  refine ⟨old,(Receipt.forget right).2,?_⟩
  intro k
  obtain ⟨_,enf,sig,stable⟩ := armedCut u fit h done log (left.cuts k)
  exact ⟨old.cuts k,(WireBridge.table_iff (old.cuts k)).mpr (reads k),enf,stable,sig⟩

theorem paired_iff
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {R : base0 → base0 → Prop}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (log : Poll.Tape v n X) (Z : Execution base0 Nat) :
    Receipt.Fits (origin H) times (joint0 H R) Z ↔
      Receipt.Series (origin H) Z times ∧
      (∀ k a b, (clip (ref0 H Y) k).cause a b → (clip Z k).cause a b) ∧
      (∀ a b, Poll.Adjacent v n a b → Z.cause (.inr a) (.inr b)) ∧ Receipt.Bound R Z := by
  rw [Receipt.union_iff]
  have main := (armed_iff u fit h done fixed0 g log Z).trans
    (and_congr (extension_iff u fit h done fixed0 g log Z) Iff.rfl)
  constructor
  · rintro ⟨first,second⟩
    obtain ⟨⟨s,cover⟩,clocks⟩ := main.mp first
    exact ⟨s,cover,clocks,(Receipt.fits_iff.mp second).2⟩
  rintro ⟨s,cover,clocks,other⟩
  exact ⟨main.mpr ⟨⟨s,cover⟩,clocks⟩,Receipt.fits_iff.mpr ⟨s,other⟩⟩

#assert_proof_axioms pairedCuts
#assert_proof_axioms paired_iff
#print axioms pairedCuts
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
