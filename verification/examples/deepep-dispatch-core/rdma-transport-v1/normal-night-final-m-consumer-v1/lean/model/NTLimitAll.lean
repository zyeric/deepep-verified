import NTLimit
import NWOpenJoint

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
open Midnight Midnight.Prefix
open FieldOrder.Crossing
open CommVerify.DeepEP.Normal (F)
variable {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {X : Execution Pulse.Node Nat} {b : Nat}
local notation "joins" J:arg => Receipt.union (Definite.allRequests u fit h done q J X)
  (ByteTighten.requests (prog J) (mixedQuiet u fit h done q) (mixedSerial u fit h done q) dates)
local notation "book" J:arg => Receipt.code (prog J) (joins J)
local notation "ticks" J:arg => Receipt.cut dates (joins J)

/-- For all mixed reads including auxiliary ones, and for *any*
    consistent slice, control versions and the optional single-alias
    tests are jointly necessary and sufficient. No future extension
    of this slice or assumption on loaded values is needed. -/
theorem allIff {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y) (log : Poll.Tape t m X)
    {V : Execution (Receipt.Event (joins H)) Nat}
    (valid : Consistent (maskP (book H) ((ticks H) k)) V) :
    let T := Fuse.dataPart V
    (Definite.StopsAt t m k X T ∧ NextLimit u fit h done q H k T) ↔
      AllReads u fit h done q H Y k T := by
  intro T
  have g := whole.call.result
  obtain ⟨ok,links,enf,_⟩ := combinedSlice u fit h done log valid
  have tests : Definite.StopsAt t m k X T ↔ WireBridge.Observed t m k T :=
    Definite.arrivedAt u fit h done log (Receipt.leftAt valid)
  rw [tests]
  constructor
  · rintro ⟨obs,bound⟩
    exact (limitIff u fit h done g.strength.fixed g.recorded ⟨ok,links,obs,enf⟩).mp bound
  intro same
  have obs : WireBridge.Observed t m k T := by
    intro a got now
    have rd : (maskP (prog H) (dates k)).access (.inr a)=.read :=
      _root_.W2.Mask.rd.mpr ⟨⟨now,.inr got⟩,Pulse.rd.mpr got⟩
    exact (same _ rd).2
  exact ⟨obs,(limitIff u fit h done g.strength.fixed g.recorded ⟨ok,links,obs,enf⟩).mpr same⟩

#assert_proof_axioms allIff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
