import NTOpenMask

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open EveningC.Reuse (Access)
set_option maxRecDepth 65536
set_option maxHeartbeats 320000

variable {B : Launch} {v t : Pair.Trace B} {n m k : Nat}
  {d c s : D} {r : Reader} {j i : Nat} {q : Posting t} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "mdl" => W2.Rise.model u fit h done
local notation "orig" => channels u h done fit
local notation "op" => IngressLabel.event u fit h done
local notation "sumE" => Carrier mdl q ⊕ Pulse.Node
local notation "dates" => WireBridge.slice mdl q
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "prog" J:arg => WireBridge.code mdl q J

/-- The right sides live entirely on v. There is no provider, suffix
    index, future event, or auxiliary execution in the tests. -/
structure Inventory (v : Pair.Trace B) (k : Nat) (q : Posting t)
    (H : Checks q → (mdl).source.g.E) : Prop where
  checks : ∀ d c s r j, Occurred v k d c s r j .metadata ↔
    ∃ x : Checks q, CheckKey x d c s r j ∧ (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)).access (.inl (.inr x))=.read
  copies : ∀ d c s r, ∀ i : ((Consumer.plan orig d).chan c).T s, ∀ b : ByteIx,
    (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)).access (.inl (.inl (op d c s (.take r true i b))))=.read ↔
      Occurred v k d c s r i.val .copy
  auxiliary : ∀ d c s r, ∀ i : ((Consumer.plan orig d).chan c).T s, ∀ b : ByteIx,
    (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)).access (.inl (.inl (op d c s (.take r false i b))))=.read ↔
      v.Finished k ∧ 1536 ≤ b.val ∧ b.val < 1544
  stores : ∀ d c s, ∀ i : ((Consumer.plan orig d).chan c).T s, ∀ b : ByteIx,
    (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)).access (.inl (.inl (op d c s (.put i b))))=.write ↔
      v.Finished k ∨ ∃ r : Reader, Occurred v k d c s r i.val .copy
  initial : ∀ d c s addr,
    (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)).access (.inl (.inl (op d c s (.old addr))))=.write ↔ v.Finished k

theorem inventory {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (g : Join.Recorded mdl q H Y) (same : Viability.PairedSame v t n)
    (cold : v.state 0 = Pair.initial B) (le : k ≤ n) :
    Inventory u fit h done v k q H := by
  have stop := finishes cold h.cold same le
  refine ⟨fun _ _ _ _ _ => inspectIff u fit h done same le g,
    copyIff u fit h done same le (q:=q) (H:=H),?_,?_,?_⟩
  · intro d c s r i b
    exact (IngressAccess.nativeMeta u fit h done (p:=q) (H:=H) k d c s r i b).trans
      (and_congr stop Iff.rfl)
  · intro d c s i b
    exact (IngressAccess.putWhenPayload u fit h done g k d c s i b).trans
      (or_congr stop (exists_congr fun r => copyIff u fit h done same le (q:=q) (H:=H) d c s r i b))
  intro d c s addr
  exact (IngressAccess.oldWrite u fit h done (p:=q) (H:=H) k d c s addr).trans stop

/-- The actual event clocks, not merely a permission to read, transfer
    across matching prefixes for both hits and misses. -/
theorem accessTransfers (same : Viability.PairedSame v t n) (le : k ≤ n)
    {kind : ForwardCredit.Use} :
    (Access (v.channel c) d s r j kind i ∧ i < k) ↔
      (Access (t.channel c) d s r j kind i ∧ i < k) :=
  ⟨fun hit => ⟨_root_.W2.Stream.copyAccess same hit.1 (Nat.lt_of_lt_of_le hit.2 le),hit.2⟩,
   fun hit => ⟨_root_.W2.Stream.copyAccess (_root_.W2.Stream.reverse same) hit.1
     (Nat.lt_of_lt_of_le hit.2 le),hit.2⟩⟩

#assert_proof_axioms inventory
#assert_proof_axioms accessTransfers
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
