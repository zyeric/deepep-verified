import NWArmed
import NWCarryMix

/-! A single full history with all restrictions. Only causality is
extended. Original version order and every original RF and value are
retained, including lagging responses. -/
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

open WireBridge (carry observe versions Window)

def issuedRun (p : Posting v) (H : Checks p → (model0).source.g.E)
    (Y : Execution (Carrier model0 p) Nat) :=
  IssueOrder.extend
    (Fuse.execution Y (Pulse.run v n) (WireBridge.carry model0 p H) (WireBridge.observe model0 p H))
    (versions v n)

local notation "issued0" argH:arg argY:arg => issuedRun u fit h done p argH argY

theorem issuedSeries
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) :
    Receipt.Series (origin H) (issued0 H Y) times :=
  IssueOrder.series (WireBridge.carrySeries fixed0 g) (WireBridge.inherits h.words)
    (WireBridge.earlyVersions model0 p)

theorem issuedCovers
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (a b : base0) (e : ((ref0 H Y)).cause a b) :
    ((issued0 H Y)).cause a b := .inl (WireBridge.carryCovers e)

theorem issuedBound
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (log : Poll.Tape v n X) : Receipt.Bound (need0 H) (issued0 H Y) := by
  have series := issuedSeries u fit h done fixed0 g
  have main := (bound_iff u fit h done fixed0 g log series).mpr
    (fun _ _ _ edge => ⟨edge.1,edge.2.1,issuedCovers u fit h done _ _ edge.2.2⟩)
  rintro a b (old|⟨i,j,rfl,rfl,adj⟩)
  · exact main a b old
  obtain ⟨wi,wj,key,pos,lt,_⟩ := adj
  exact IssueOrder.step (R := versions v n) (a := .inr i) (b := .inr j)
    ⟨⟨wi,wj,key,lt⟩,pos⟩

theorem armedConcrete
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (log : Poll.Tape v n X) :
    Receipt.Series (armed0 H) (Receipt.lift (need0 H) (issued0 H Y)) (when0 H) ∧
    Fuse.dataPart (Receipt.lift (need0 H) (issued0 H Y)) = (issued0 H Y) ∧
    ((issued0 H Y)).readsFrom = ((ref0 H Y)).readsFrom ∧ ((issued0 H Y)).readValue = ((ref0 H Y)).readValue ∧
    ((issued0 H Y)).coherence = ((ref0 H Y)).coherence ∧
    (∀ a b, ((ref0 H Y)).cause a b → ((issued0 H Y)).cause a b) ∧ Window v n X (issued0 H Y) := by
  have series := issuedSeries u fit h done fixed0 g
  have s := Receipt.expand series (issuedBound u fit h done fixed0 g log)
  refine ⟨s,rfl,rfl,rfl,rfl,issuedCovers u fit h done,?_⟩
  apply (WireBridge.window_iff log series.cuts (armedOrder u fit h done s)
    (fun i => (armedCut u fit h done log (s.cuts i)).2.2.1)).mp
  exact fun _ _ _ _ => rfl

#assert_proof_axioms issuedSeries
#assert_proof_axioms issuedCovers
#assert_proof_axioms issuedBound
#assert_proof_axioms armedConcrete
#print axioms armedConcrete
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
