import MNTicket
import NTLimitAll

/-! A sparse test for all cuts, including unprojected reads.
Only at completion and only for a live next alias is an extra
ticket check needed. The two per-cut tests are equated under
the control condition, never on unrestricted executions. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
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

theorem sparse (obs : Definite.Observations u fit h done q H Y)
    (log : Poll.Tape t m X) (ok : Consistent part0 V) :
    Same part0 V (Receipt.lift both0 Y0) ↔ StopsAt t m k X C0 ∧
      ByteFace.Open.NextLimit u fit h done q H k C0 :=
  (same_iff ok).trans (ByteFace.Open.allIff u fit h done obs log ok).symm

theorem ticket_iff (obs : Definite.Observations u fit h done q H Y)
    (log : Poll.Tape t m X) (ok : Consistent part0 V) (test : StopsAt t m k X C0) :
    Ceiling u fit h done q H k C0 ↔ ByteFace.Open.NextLimit u fit h done q H k C0 := by
  have first := signal_iff u fit h done obs.call.result log ok
  have next := sparse u fit h done obs log ok
  exact ⟨fun le => (next.mp (first.mpr ⟨test,le⟩)).2,
    fun lt => (first.mp (next.mpr ⟨test,lt⟩)).2⟩

theorem sparseSeries (obs : Definite.Observations u fit h done q H Y)
    (log : Poll.Tape t m X) (run : Receipt.Series arm0 V time0) :
    (∀ k, Same (maskP arm0 (time0 k)) (maskX V (time0 k)) (Receipt.lift both0 Y0)) ↔
      Definite.Stops t m X C0 ∧ ByteFace.Open.NextLimit u fit h done q H m C0 := by
  have each := (Definite.testsForJoint u fit h done log run).2.1
  rw [all_iff u fit h done obs.call.result log run]
  constructor
  · rintro ⟨pass,limit⟩
    exact ⟨pass,(ticket_iff u fit h done obs log (run.cuts m) (each.mp pass m)).mp limit⟩
  rintro ⟨pass,limit⟩
  exact ⟨pass,(ticket_iff u fit h done obs log (run.cuts m) (each.mp pass m)).mpr limit⟩

#assert_proof_axioms sparse
#assert_proof_axioms ticket_iff
#assert_proof_axioms sparseSeries
#print axioms sparseSeries
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
