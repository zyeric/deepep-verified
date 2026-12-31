import NWOpenRead

/-! Lift the named original read, including its writer, through the
selected posting into any consistent mixed comparison. Physical time
is tested independently of the logical cut. A logical write may already
have occurred when its physical destination is not yet live. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open EveningC (Read)
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k b : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {p : Posting v} {q : Posting t}
    {X : Execution Pulse.Node Nat} {A : Execution (Event p) Nat}
    {c : D} {w : Word} {l : L}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "source0" => _root_.W2.Stream.trace u.bytes cold p

local notation "mix" argH:arg => WireBridge.code model0 q argH
local notation "view0" => WireBridge.slice model0 q
local notation "strong0" argH:arg => allRequests u fit h done q argH X
local notation "arm0" argH:arg => Receipt.code (mix argH) (strong0 argH)
local notation "front0" argH:arg => Receipt.cut view0 (strong0 argH)

def DataReads (cold : v.state 0 = Pair.initial B)
    (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Y : Execution (Carrier model0 q) Nat) (k : Nat) {p : Posting v}
    (A : Execution (Event p) Nat) :=
  (∀ i : Event p, (∃ e, Touch model0 q cold k i e) ↔
    byCut (_root_.W2.Stream.trace u.bytes cold p) k i) ∧
  ∀ i e, Touch model0 q cold k (p := p) i e →
    (prefixAt u.bytes cold p k).access i = .read →
    Touch model0 q cold k (A.readsFrom i) (Y.readsFrom e) ∧
    ∀ b C, Consistent (maskP (WireBridge.code model0 q H) (WireBridge.slice model0 q b)) C →
      ∀ writer a, Read (maskP (WireBridge.code model0 q H) (WireBridge.slice model0 q b))
        C (.inl e) writer a ↔
        Live model0 q b e ∧ writer = .inl (Y.readsFrom e) ∧ a = A.readValue i

theorem dataReads
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat}
    (obs : Definite.Observations u fit h done q H Y)
    (trace0 : Observes model0 q H Y cold k A) :
    DataReads u fit h done cold q H Y k A := by
  refine ⟨trace0.domain,?_⟩
  intro i e touch rd
  obtain ⟨src,actual,_⟩ := trace0.reads i e touch rd
  obtain ⟨j,_,mapped⟩ := touch.2
  refine ⟨src,?_⟩
  intro b C ok writer a
  constructor
  · intro hit
    have canonical := obs.matched b C ok j e mapped hit.read
    exact ⟨(_root_.W2.Mask.rd.mp hit.read).1,hit.source.symm.trans canonical.source,
      hit.loaded.symm.trans (canonical.loaded.trans actual.loaded)⟩
  rintro ⟨live0,rfl,rfl⟩
  rw [← actual.loaded]
  exact obs.matched b C ok j e mapped (_root_.W2.Mask.rd.mpr ⟨live0,actual.read⟩)

theorem dataFromLink
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat}
    {T : Execution (Event q) Nat}
    (obs : Definite.Observations u fit h done q H Y)
    (attached : Linked model0 q H Y n cold A T) :
    ∀ k, k ≤ n → DataReads u fit h done cold q H Y k A :=
  fun _ le => dataReads u fit h done obs (attached.prefixViews _ le).2

#assert_proof_axioms dataReads
#assert_proof_axioms dataFromLink
#print axioms dataFromLink
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
