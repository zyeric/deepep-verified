import NWStamp
import EVFreeTable

/-! Both observer tables, including exclusions at wrong keys, sources or
values. These consequences of the data-side publications do not need
even well-formedness of the independent control log. -/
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

theorem queueStamp
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Receipt.Event (plan0 H)) Nat}
    (g : Resolved model0 p H Y)
    (ok : Consistent (cut0 (strong0 H) ((date0 H) k)) T) :
    QueueOrder u fit h done p k (Fuse.dataPart T) :=
  queueOfEdges u fit h done g (Receipt.project ok) (dataStamp u fit h done ok)

theorem reportsStamp
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Receipt.Event (plan0 H)) Nat}
    (g : Resolved model0 p H Y)
    (ok : Consistent (cut0 (strong0 H) ((date0 H) k)) T) :
    ∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
      Reports u fit h done p H Y k (Fuse.dataPart T) d r s t j :=
  (allQueries u fit h done g (Receipt.project ok)).mpr (queueStamp u fit h done g ok)

theorem bothObservers
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Receipt.Event (plan0 H)) Nat}
    (g : Resolved model0 p H Y)
    (ok : Consistent (cut0 (strong0 H) ((date0 H) k)) T)
    {d : D} (x : Visit v d n) (f : F) (w : base0) (a : Nat) :
    (Read (cut0 (origin H) (times k)) (Fuse.dataPart T)
      (.inl (.inl (DHost.sample ((model0).observers.host d) x.row f))) w a ↔
      n ≤ k ∧ w = .inl (emitter model0 p x f) ∧ a = resultWord u x f) ∧
    (Read (cut0 (origin H) (times k)) (Fuse.dataPart T)
      (.inl (.inl (queueRead model0 x.row f))) w a ↔
      n ≤ k ∧ w = .inl (emitter model0 p x f) ∧ a = resultWord u x f) := by
  have valid := Receipt.project ok
  exact ⟨hostOnly u fit h done g.strength.fixed g.recorded valid x f w a,
    (fetchOnly u fit h done g.strength.fixed g.recorded valid x f).mpr
      (fun le => queueStamp u fit h done g ok le d x f) w a⟩

#assert_proof_axioms queueStamp
#assert_proof_axioms reportsStamp
#assert_proof_axioms bothObservers
#print axioms bothObservers
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
