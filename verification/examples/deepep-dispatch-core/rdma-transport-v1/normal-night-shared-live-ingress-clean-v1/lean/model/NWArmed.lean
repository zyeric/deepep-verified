import NWFit
import NWWindow

/-! Add between-writer notifications solely at adjacent positive strict
versions. They suffice for chronological consistency. Neither the
returned numbers nor the selected writes in the comparison are known. -/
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

open WireBridge (Stable Unswapped Window)

def allRequests (p : Posting v) (H : Checks p → (model0).source.g.E)
    (X : Execution Node Nat) (a b : Carrier model0 p ⊕ Node) :=
  requests u fit h done p H X a b ∨
    ∃ t w, a = .inr t ∧ b = .inr w ∧ Poll.Adjacent v n t w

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

theorem armedStep
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (ok : Consistent (cut0 (armed0 H) ((when0 H) k)) E)
    (a b : Node) (adj : Poll.Adjacent v n a b) (seen : Pulse.clock b ≤ k) :
    (Fuse.dataPart E).cause (.inr a) (.inr b) :=
  Receipt.forces (P := origin H) (R := need0 H) (U := times) (k := k) (T := E) ok
    (a := .inr a) (b := .inr b)
    ⟨Nat.le_trans (Nat.le_of_lt adj.2.2.2.2.1) seen,.inl adj.1⟩ ⟨seen,.inl adj.2.1⟩
    (.inr ⟨a,b,rfl,rfl,adj⟩)

theorem armedCut
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (log : Poll.Tape v n X) (ok : Consistent (cut0 (armed0 H) ((when0 H) k)) E) :
    Consistent (cut0 (origin H) (times k)) (Fuse.dataPart E) ∧
    Enforces u fit h done p H k (Fuse.dataPart (Fuse.dataPart E)) ∧
    Signals v n k (Fuse.dataPart E) ∧ Stable v n k (Fuse.dataPart E) := by
  have valid := Receipt.project ok
  refine ⟨valid,?_,?_,WireBridge.issuedStable valid (armedStep u fit h done ok)⟩
  · intro i j req
    exact Receipt.forces (P := origin H) (R := need0 H) (U := times) (k := k) (T := E) ok (a := .inl (.inl i)) (b := .inl (.inl j)) req.1 req.2.1
      (.inl (.inl ⟨i,j,k,rfl,rfl,req⟩))
  intro r rd seen
  have live : Pulse.live v n k r := ⟨seen,.inr rd⟩
  have prev := Pulse.atCut h.words k r live (Pulse.rd.mpr rd)
  exact Receipt.forces (P := origin H) (R := need0 H) (U := times) (k := k) (T := E) ok (a := .inr (Pulse.source v r)) (b := .inr r) prev live
    (.inl (.inr ⟨_,_,rfl,rfl,log.anchor rd⟩))

/-- This exact statement also identifies the extra cost of issuer order
over the scheme serving only the data and the load anchors. -/
theorem armed_iff
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (log : Poll.Tape v n X) (Z : Execution base0 Nat) :
    (∃ E, Receipt.Series (armed0 H) E (when0 H) ∧ Fuse.dataPart E = Z) ↔
    (∃ T, Receipt.Series (strong0 H) T (date0 H) ∧ Fuse.dataPart T = Z) ∧
      ∀ a b, Poll.Adjacent v n a b → Z.cause (.inr a) (.inr b) := by
  rw [Receipt.series_iff (origin H) Z times (need0 H),extension_iff u fit h done fixed0 g log Z]
  constructor
  · rintro ⟨s,keep⟩
    exact ⟨⟨s,(bound_iff u fit h done fixed0 g log s).mp (fun i j e => keep i j (.inl e))⟩,
      fun a b adj => keep _ _ (.inr ⟨a,b,rfl,rfl,adj⟩)⟩
  rintro ⟨⟨s,cover⟩,issued⟩
  refine ⟨s,?_⟩
  rintro a b (base|⟨i,j,rfl,rfl,adj⟩)
  · exact (bound_iff u fit h done fixed0 g log s).mpr cover _ _ base
  exact issued i j adj

theorem armedOrder
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (s : Receipt.Series (armed0 H) E (when0 H)) :
    Unswapped v n n (Fuse.dataPart E) := by
  have valid := (Receipt.forget s).1.valid
  have held := (Receipt.forget s).2
  intro a b adj _ rev
  have step := held _ _ (.inr ⟨a,b,rfl,rfl,adj⟩)
  obtain ⟨right,left,loc⟩ := valid.coherenceTyped rev
  exact valid.coherenceIrrefl _ (valid.coherenceTrans rev
    (valid.causalWritesCoherent left right loc.symm step))

theorem armedReads
    {H : Checks p → (model0).source.g.E} {E : Execution (Receipt.Event (need0 H)) Nat}
    (log : Poll.Tape v n X) (s : Receipt.Series (armed0 H) E (when0 H)) :
    Window v n X (Fuse.dataPart E) ↔ ∀ k r w a,
      Read (cut0 (origin H) (times k)) (clip (Fuse.dataPart E) k) (.inr r) w a ↔
        Pulse.Reads v n r ∧ Pulse.clock r ≤ k ∧
          w = .inr (Pulse.source v r) ∧ a = Pulse.number v r :=
  WireBridge.windowsTable log (Receipt.forget s).1.cuts (armedOrder u fit h done s)
    (fun k => (armedCut u fit h done log (s.cuts k)).2.2.1)

#assert_proof_axioms armedStep
#assert_proof_axioms armedCut
#assert_proof_axioms armed_iff
#assert_proof_axioms armedOrder
#assert_proof_axioms armedReads
#print axioms armedReads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
