import NWLog
import NWReceiptSeries
import EVTogether

/-! The strengthening is fixed before choosing a candidate. A masked
protocol can service missing local queue/rail predecessors and the
anchor of an independent log using one private channel per target.
No reads of candidate execution fields enter the program. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open Pulse (Node)
open WireBridge (Observed slice)
open EveningC (Read)
set_option maxRecDepth 2304
set_option maxHeartbeats 195000
set_option pp.maxSteps 480

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "base0" => Carrier model0 p ⊕ Node
local notation "sub0" => _root_.W2.Mask.execution
local notation "cut0" => _root_.W2.Mask.program

/-- The first clause depends only on direct program edges, local clocks,
row links, addresses and the schedule. The second selects the maximal
causally arrived release for that load in the input log. -/
def requests (p : Posting v) (H : Checks p → (model0).source.g.E)
    (X : Execution Node Nat) (a b : Carrier model0 p ⊕ Node) :=
  (∃ i j k, a = .inl (.inl i) ∧ b = .inl (.inl j) ∧ Needed u fit h done p H k i j) ∨
  (∃ w r, a = .inr w ∧ b = .inr r ∧ Poll.Anchor v n X w r)

variable {X : Execution Node Nat}
local notation "origin" f:arg => WireBridge.code model0 p f
local notation "times" => slice model0 p
local notation "plan0" f:arg => requests u fit h done p f X
local notation "strong0" f:arg => Receipt.code (origin f) (plan0 f)
local notation "date0" f:arg => Receipt.cut times (plan0 f)
local notation "ref0" f:arg y:arg => WireBridge.run model0 p f y
local notation "clip" t:arg i:arg => sub0 t (times i)

theorem dataStamp {H : Checks p → (model0).source.g.E}
    {T : Execution (Receipt.Event (plan0 H)) Nat}
    (ok : Consistent (cut0 (strong0 H) ((date0 H) k)) T) :
    Enforces u fit h done p H k (Fuse.dataPart (Fuse.dataPart T)) := by
  intro i j req
  exact Receipt.forces (P := (origin H)) (R := (plan0 H)) (U := times) (k := k) (T := T) ok (a := .inl (.inl i)) (b := .inl (.inl j)) req.1 req.2.1
    (.inl ⟨i,j,k,rfl,rfl,req⟩)

theorem wordStamp {H : Checks p → (model0).source.g.E}
    {T : Execution (Receipt.Event (plan0 H)) Nat}
    (log : Poll.Tape v n X) (ok : Consistent (cut0 (strong0 H) ((date0 H) k)) T) :
    Signals v n k (Fuse.dataPart T) := by
  intro r rd seen
  have live : Pulse.live v n k r := ⟨seen,.inr rd⟩
  have prev := Pulse.atCut h.words k r live (Pulse.rd.mpr rd)
  exact Receipt.forces (P := (origin H)) (R := (plan0 H)) (U := times) (k := k) (T := T) ok (a := .inr (Pulse.source v r)) (b := .inr r) prev live
    (.inr ⟨_,_,rfl,rfl,log.anchor rd⟩)

/-- One arbitrary cut suffices for both implications. The projection
retains all the preexisting data and control events. -/
theorem stamped {H : Checks p → (model0).source.g.E}
    {T : Execution (Receipt.Event (plan0 H)) Nat}
    (log : Poll.Tape v n X) (ok : Consistent (cut0 (strong0 H) ((date0 H) k)) T) :
    Consistent (cut0 (origin H) (times k)) (Fuse.dataPart T) ∧
    Enforces u fit h done p H k (Fuse.dataPart (Fuse.dataPart T)) ∧
    Signals v n k (Fuse.dataPart T) :=
  ⟨Receipt.project (P := (origin H)) (R := (plan0 H)) (U := times) (k := k) (T := T) ok,dataStamp u fit h done (p := p) (H := H) (X := X) (k := k) (T := T) ok,wordStamp u fit h done (p := p) (H := H) (X := X) (k := k) (T := T) log ok⟩

theorem covers {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    {T : Execution (Receipt.Event (plan0 H)) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (log : Poll.Tape v n X) (ok : Consistent (cut0 (strong0 H) ((date0 H) k)) T) :
    ∀ a b, (clip (ref0 H Y) k).cause a b → (Fuse.dataPart T).cause a b :=
  (together u fit h done (p := p) (H := H) (Y := Y) (k := k) (T := Fuse.dataPart T) fixed0 g (Receipt.project (P := (origin H)) (R := (plan0 H)) (U := times) (k := k) (T := T) ok)).mpr
    (stamped u fit h done (p := p) (H := H) (X := X) (k := k) (T := T) log ok).2

#assert_proof_axioms dataStamp
#assert_proof_axioms wordStamp
#assert_proof_axioms stamped
#assert_proof_axioms covers
#print axioms covers
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
