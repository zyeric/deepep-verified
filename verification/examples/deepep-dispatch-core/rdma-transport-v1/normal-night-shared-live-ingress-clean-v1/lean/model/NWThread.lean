import NWCut
import NWClosed

/-! Couple the cut-local and series semantics, retaining a concrete
nonempty witness with one projection for the entire duration. -/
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

theorem allTests
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (log : Poll.Tape v n X) (s : Receipt.Series (armed0 H) E (when0 H)) :
    Stops v n X (Fuse.dataPart E) ↔ ∀ k, StopsAt v n k X (clip (Fuse.dataPart E) k) := by
  rw [guards_iff u fit h done log s]
  exact ⟨fun all k => (cutTable u fit h done log (s.cuts k)).mpr (all k),
    fun all k => (cutTable u fit h done log (s.cuts k)).mp (all k)⟩

theorem legalThread
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Resolved model0 p H Y) (log : Poll.Tape v n X) :
    ∃ E, Receipt.Series (armed0 H) E (when0 H) ∧
      let Z := Fuse.dataPart E
      Z.readsFrom = ((ref0 H Y)).readsFrom ∧ Z.readValue = ((ref0 H Y)).readValue ∧
        Z.coherence = ((ref0 H Y)).coherence ∧ (∀ i j, ((ref0 H Y)).cause i j → Z.cause i j) ∧
          ∀ k, StopsAt v n k X (clip Z k) := by
  obtain ⟨T,run,src,val,co,old,tests⟩ := (certifyIssue u fit h done g log).realized
  exact ⟨T,run,src,val,co,old,(allTests u fit h done log run).mp tests⟩

#assert_proof_axioms allTests
#assert_proof_axioms legalThread
#print axioms legalThread
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
