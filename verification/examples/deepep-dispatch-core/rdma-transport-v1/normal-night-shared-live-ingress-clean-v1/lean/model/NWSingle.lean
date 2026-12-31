import NWBorder
import NWArmed
import EVFreeTable

/-! After issuer order is installed, one negative test at most per
effective load. The test is absent at a non-lagging load. Earlier
releases and unrelated extra dependencies are unconstrained. -/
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

open WireBridge (Window)

def Stops {A : Type} (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat)
    (Z : Execution (A ⊕ Node) Nat) :=
  ∀ r, Pulse.Reads v n r → ∀ a, Poll.Border v n X r a → ¬ Z.cause (.inr a) (.inr r)

theorem oneTest
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (s : Receipt.Series (armed0 H) E (when0 H)) :
    Stops v n X (Fuse.dataPart E) ↔ Window v n X (Fuse.dataPart E) := by
  obtain ⟨base,bound⟩ := Receipt.forget s
  constructor
  · intro stop r rd b wr loc pos lt edge
    apply Classical.byContradiction
    intro missing
    obtain ⟨a,first,le⟩ := Poll.earliest (v := v) (n := n) (r := r) (b := b) (X := X)
      ⟨wr,loc,pos,lt,missing⟩
    apply stop r rd a first
    have same := first.1.2.1.trans loc.symm
    rcases Nat.lt_or_eq_of_le le with before|eq
    · have cause := Poll.along
        (S0 := fun i j => (Fuse.dataPart E).cause (.inr i) (.inr j))
        (fun i j adj => bound _ _ (.inr ⟨i,j,rfl,rfl,adj⟩))
        (fun _ _ _ => base.valid.causeTrans) first.1.1 wr same first.1.2.2.1 before
      exact base.valid.causeTrans cause edge
    rw [Pulse.writerKey first.1.1 wr same eq]
    exact edge
  rintro cap r rd a ⟨⟨wr,loc,pos,lt,no⟩,_⟩ edge
  exact no (cap r rd a wr loc pos lt edge)

theorem guards_iff
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (log : Poll.Tape v n X) (s : Receipt.Series (armed0 H) E (when0 H)) :
    Stops v n X (Fuse.dataPart E) ↔ ∀ k r w a,
      Read (cut0 (origin H) (times k)) (clip (Fuse.dataPart E) k) (.inr r) w a ↔
        Pulse.Reads v n r ∧ Pulse.clock r ≤ k ∧
          w = .inr (Pulse.source v r) ∧ a = Pulse.number v r :=
  (oneTest u fit h done s).trans (armedReads u fit h done log s)

theorem allCuts
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {E : Execution (Receipt.Event (need0 H)) Nat}
    (g : Resolved model0 p H Y) (log : Poll.Tape v n X)
    (s : Receipt.Series (armed0 H) E (when0 H)) (stop : Stops v n X (Fuse.dataPart E)) :
    ∀ k, let C := clip (Fuse.dataPart E) k
      Consistent (cut0 (origin H) (times k)) C ∧
      (∀ a b, (clip (ref0 H Y) k).cause a b → C.cause a b) ∧
      Observed v n k C ∧ WireBridge.Stable v n k C ∧ Signals v n k C ∧
      Enforces u fit h done p H k (Fuse.dataPart C) ∧ QueueOrder u fit h done p k C ∧
      (∀ d r t i j, n ≤ k ∧ (Output.keys B d r)[j]? = some (t,i) ↔
        Reports u fit h done p H Y k C d r t i j) := by
  intro k C
  obtain ⟨valid,hard,sig,co⟩ := armedCut u fit h done log (s.cuts k)
  have obs := (WireBridge.table_iff valid).mpr
    ((guards_iff u fit h done log s).mp stop k)
  have q0 := queueOfEdges u fit h done g valid hard
  exact ⟨valid,(together u fit h done g.strength.fixed g.recorded valid).mpr ⟨hard,sig⟩,
    obs,co,sig,hard,q0,(allQueries u fit h done g valid).mpr q0⟩

#assert_proof_axioms oneTest
#assert_proof_axioms guards_iff
#assert_proof_axioms allCuts
#print axioms allCuts
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
