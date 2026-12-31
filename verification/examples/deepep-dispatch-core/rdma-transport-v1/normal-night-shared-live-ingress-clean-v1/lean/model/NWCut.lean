import NWFirst
import NWArmed
import NWResults

/-! No compatibility is assumed between individually presented cuts.
The sole negative check is against a fixed first missing version per
active load when that version is present. -/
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

open Pulse (Reads Writes clock key)
open WireBridge (LocalCap Stable)

def StopsAt {A : Type} (v : Pair.Trace B) (n k : Nat) (X : Execution Node Nat)
    (Z : Execution (A ⊕ Node) Nat) :=
  ∀ r, Reads v n r → clock r ≤ k → ∀ a,
    Poll.FirstMiss v n X r a → clock a ≤ k → ¬ Z.cause (.inr a) (.inr r)

theorem singleAt
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (ok : Consistent (cut0 (armed0 H) ((when0 H) k)) E) :
    StopsAt v n k X (Fuse.dataPart E) ↔ LocalCap v n k X (Fuse.dataPart E) := by
  have valid := Receipt.project ok
  constructor
  · intro stop r rd seen b wb loc pos live0 hit
    apply Classical.byContradiction
    intro missing
    obtain ⟨a,first,le⟩ := Poll.firstMissOf (v := v) (n := n) (r := r) (b := b) (X := X)
      ⟨wb,loc,pos,missing⟩
    apply stop r rd seen a first (Nat.le_trans le live0)
    have same := first.1.2.1.trans loc.symm
    rcases Nat.lt_or_eq_of_le le with before|eq
    · have edge := Poll.alongCut
        (S0 := fun i j => (Fuse.dataPart E).cause (.inr i) (.inr j))
        (armedStep u fit h done ok) (fun _ _ _ => valid.causeTrans)
        first.1.1 wb same first.1.2.2.1 before live0
      exact valid.causeTrans edge hit
    rw [Pulse.writerKey first.1.1 wb same eq]
    exact hit
  rintro cap r rd seen a ⟨⟨wa,same,pos,no⟩,_⟩ live0 edge
  exact no (cap r rd seen a wa same pos live0 edge)

theorem arrivedAt
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (log : Poll.Tape v n X) (ok : Consistent (cut0 (armed0 H) ((when0 H) k)) E) :
    StopsAt v n k X (Fuse.dataPart E) ↔ Observed v n k (Fuse.dataPart E) := by
  obtain ⟨valid,_,sig,co⟩ := armedCut u fit h done log ok
  rw [singleAt u fit h done ok,WireBridge.cap_iff log valid co]
  exact ⟨fun x => ⟨sig,x⟩,fun x => x.2⟩

theorem cutTable
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (log : Poll.Tape v n X) (ok : Consistent (cut0 (armed0 H) ((when0 H) k)) E) :
    StopsAt v n k X (Fuse.dataPart E) ↔ ∀ r w a,
      Read (cut0 (origin H) (times k)) (Fuse.dataPart E) (.inr r) w a ↔
        Reads v n r ∧ clock r ≤ k ∧
          w = .inr (Pulse.source v r) ∧ a = Pulse.number v r :=
  (arrivedAt u fit h done log ok).trans (WireBridge.table_iff (Receipt.project ok))

theorem dataAt
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {E : Execution (Receipt.Event (need0 H)) Nat}
    (g : Resolved model0 p H Y)
    (log : Poll.Tape v n X) (ok : Consistent (cut0 (armed0 H) ((when0 H) k)) E) :
    let C := Fuse.dataPart E
    Consistent (cut0 (origin H) (times k)) C ∧ Stable v n k C ∧ Signals v n k C ∧
      Enforces u fit h done p H k (Fuse.dataPart C) ∧ QueueOrder u fit h done p k C ∧
      (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
        Reports u fit h done p H Y k C d r s t j) := by
  obtain ⟨valid,hard,sig,co⟩ := armedCut u fit h done log ok
  have queue0 := queueOfEdges u fit h done g valid hard
  exact ⟨valid,co,sig,hard,queue0,(allQueries u fit h done g valid).mpr queue0⟩

#assert_proof_axioms singleAt
#assert_proof_axioms arrivedAt
#assert_proof_axioms cutTable
#assert_proof_axioms dataAt
#print axioms cutTable
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
