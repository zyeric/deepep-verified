import MNSignal

/-! A check for the remaining completed metadata reads. Only compare
the source ticket to the operation's ticket. Equality of events,
read values and ordering are not supplied. For one series the
check at the completion cut suffices for every mask. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 7800000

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

local notation "quiet0" => ByteFace.mixedQuiet u fit h done q
local notation "seq0" => ByteFace.mixedSerial u fit h done q
local notation "pay0" => ByteTighten.requests P0 quiet0 seq0 cal0
local notation "both0" => Receipt.union (allRequests u fit h done q H X) pay0
local notation "arm0" => Receipt.code P0 both0
local notation "time0" => Receipt.cut cal0 both0
local notation "part0" => maskP arm0 (time0 k)
variable {V : Execution (Receipt.Event (Receipt.union (allRequests u fit h done q H X)
      (ByteTighten.requests (WireBridge.code (W2.Rise.model u fit h done) q H)
        (ByteFace.mixedQuiet u fit h done q) (ByteFace.mixedSerial u fit h done q)
        (WireBridge.slice (W2.Rise.model u fit h done) q)))) Nat}
local notation "C0" => Fuse.dataPart V

open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
local notation "ch0" => channels u h done fit
local notation "op0" => IngressLabel.event u fit h done
local notation "whole0" => maskP (added z0 q (Join.guarded u h.cold q m) H) (Live z0 q k)

def Ceiling (q : Posting t) (H : Checks q → (z0).source.g.E) (k : Nat)
    (Z : Execution (Carrier z0 q ⊕ Pulse.Node) Nat) :=
  let P := maskP (WireBridge.code z0 q H) (WireBridge.slice z0 q k)
  ∀ d c s : D, ∀ r : Reader, ∀ i : ((Consumer.plan ch0 d).chan c).T s, ∀ b : ByteIx,
    let a : Carrier z0 q ⊕ Pulse.Node := .inl (.inl (op0 d c s (.take r false i b)))
    P.access a = .read → ByteFace.mixedSerial u fit h done q (Z.readsFrom a) ≤ i.val + 1

theorem covered {Z : Execution ev0 Nat} (g : Resolved z0 q H Y)
    (agree : Matched u fit h done q H Y k Z) :
    Ceiling u fit h done q H k Z := by
  unfold Ceiling
  intro P d c s r i b a rd
  have silent : quiet0 a := IngressLabel.unexposed u fit h done d c s (.take r false i b)
  have num : seq0 a = i.val + 1 := (IngressLabel.takeLabel u fit h done d c s r false i b).2.1
  have data := ByteFace.mixedData u fit h done g.strength.fixed g.recorded
  rw [(agree a rd).1,data.rf a silent (_root_.W2.Mask.rd.mp rd).2,num]
  exact Nat.le_refl _

theorem ceilingBefore {Z : Execution ev0 Nat} (pending : ¬t.Finished k) :
    Ceiling u fit h done q H k Z := by
  unfold Ceiling
  intro P d c s r i b a rd
  exact (pending ((IngressAccess.nativeMeta u fit h done (p := q) (H := H)
    k d c s r i b).mp rd).1).elim

theorem ceilingAfter {Z : Execution ev0 Nat}
    (bound : Ceiling u fit h done q H m Z) : Ceiling u fit h done q H k Z := by
  unfold Ceiling
  intro P d c s r i b a rd
  have read := (IngressAccess.nativeMeta u fit h done (p := q) (H := H)
    k d c s r i b).mp rd
  exact bound d c s r i b ((IngressAccess.nativeMeta u fit h done (p := q) (H := H)
    m d c s r i b).mpr ⟨done,read.2⟩)

theorem projection_iff (g : Resolved z0 q H Y) (log : Poll.Tape t m X)
    (ok : Consistent part0 V) :
    Matched u fit h done q H Y k C0 ↔ StopsAt t m k X C0 ∧ Ceiling u fit h done q H k C0 := by
  constructor
  · intro agree
    obtain ⟨_,_,_,_,_,_,_,test,_⟩ := Definite.pairedAt u fit h done g log ok
    exact ⟨test.mpr (observed u fit h done agree),covered u fit h done g agree⟩
  rintro ⟨guard,limit⟩ a rd
  have win := (window_iff u fit h done g log ok).mp guard
  rcases ByteFace.onlyLateMask u fit h done g.strength.fixed g.recorded win rd with yes |
    ⟨_,d,c,s,r,i,j,b,rfl,rf,_,_,earlier,_⟩
  · exact yes
  have le := limit d c s r i b rd
  have code : seq0 (.inl (.inl (op0 d c s (.put j b)))) = j.val+1 :=
    (IngressLabel.putLabel u fit h done d c s j b).2.2.1
  rw [rf,code] at le
  exact (Nat.not_lt_of_ge le (Nat.succ_lt_succ earlier)).elim

theorem signal_iff (g : Resolved z0 q H Y) (log : Poll.Tape t m X)
    (ok : Consistent part0 V) :
    Same part0 V (Receipt.lift both0 Y0) ↔
      StopsAt t m k X C0 ∧ Ceiling u fit h done q H k C0 :=
  (same_iff ok).trans (projection_iff u fit h done g log ok)

theorem all_iff (g : Resolved z0 q H Y) (log : Poll.Tape t m X)
    (run : Receipt.Series arm0 V time0) :
    (∀ k, Same (maskP arm0 (time0 k)) (maskX V (time0 k)) (Receipt.lift both0 Y0)) ↔
      Definite.Stops t m X C0 ∧ Ceiling u fit h done q H m C0 := by
  have all := (Definite.testsForJoint u fit h done log run).2.1
  constructor
  · intro agrees
    have each (k : Nat) := (signal_iff u fit h done g log (run.cuts k)).mp (agrees k)
    exact ⟨all.mpr (fun k => (each k).1),(each m).2⟩
  rintro ⟨stop,bound⟩ k
  exact (signal_iff u fit h done g log (run.cuts k)).mpr
    ⟨all.mp stop k,ceilingAfter u fit h done (k := k) bound⟩

#assert_proof_axioms covered
#assert_proof_axioms ceilingBefore
#assert_proof_axioms ceilingAfter
#assert_proof_axioms projection_iff
#assert_proof_axioms signal_iff
#assert_proof_axioms all_iff
#print axioms all_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
