import EVWordUnique
import EVWireRelay

/-! A local semantic test for the actual control handoff. An alternative
only has to be consistent for the selected program (possibly just one
cut) and to produce one sampled number. There is no assumption about
its RF, its coherence, or the cause of any other address. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Program Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Pulse (Node Writes Reads DistinctAt)
open EveningC (Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

local notation "mp0" => _root_.W2.Mask.program
section Generic
variable {E A : Type} {P : Program E A Nat} {X T : Execution E Nat}
    {a w r b : E} {value : Nat}

theorem synced (hit : Read P X r w value) (rel : P.release w)
    (acq : P.acquire r) (scope : P.scopeCompatible w r)
    (single : DistinctAt P w) (ok : Consistent P T) (num : T.readValue r = value) :
    Read P T r w value := by
  have rf := (single.matching ok hit.read hit.same).mpr (num.trans hit.stored.symm)
  have causal : T.cause w r := by
    rw [← rf] at rel scope ⊢
    exact ok.directSyncCausal hit.read rel acq scope
  exact ⟨hit.read,hit.write,hit.same,causal,rf,num,hit.stored⟩

theorem Passing.forced (h : Passing P X a w r b value)
    (single : DistinctAt P w) (ok : Consistent P T) :
    Passing P T a w r b value ↔ T.readValue r = value := by
  refine ⟨fun p => p.exactRead.loaded,?_⟩
  intro num
  have rd := synced h.exactRead h.release h.acquire h.scope single ok num
  exact ⟨h.sent,rd,h.release,h.acquire,h.scope,h.used,
    ok.programOrderCausal h.sent,ok.programOrderCausal h.used,
    ok.handoff rd.read rd.source h.release h.acquire h.scope h.sent h.used⟩
end Generic

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {a b : Carrier z p} {w r : Node} {value : Nat}
    {T : Execution (Carrier z p ⊕ Node) Nat}

local notation "prog" => code z p H
local notation "atK" => slice z p k
local notation "cutP" => mp0 prog atK

theorem distinct (write : Writes v n w) : DistinctAt prog (.inr w) := by
  rintro (a|b) wr loc num
  · cases loc
  exact congrArg Sum.inr (Pulse.uniqueWord write b wr (Sum.inr.inj loc) num)

theorem restoreAt (read : Reads v n r) (seen : Pulse.clock r ≤ k)
    (ok : Consistent cutP T) :
    Read cutP T (.inr r) (.inr (Pulse.source v r)) (Pulse.number v r) ↔
      T.readValue (.inr r) = Pulse.number v r := by
  obtain ⟨wr,loc,num,_⟩ := Pulse.backed h.words read
  have live : Pulse.live v n k r := ⟨seen,.inr read⟩
  have prior : Pulse.live v n k (Pulse.source v r) :=
    Pulse.atCut h.words k r live (Pulse.rd.mpr read)
  have single : DistinctAt cutP (.inr (Pulse.source v r)) :=
    (distinct (z := z) (p := p) (H := H) wr).restrict
  have typed : (cutP).access (.inr r) = .read :=
    _root_.W2.Mask.rd.mpr ⟨live,Pulse.rd.mpr read⟩
  have addr : (cutP).address (.inr (Pulse.source v r)) = (cutP).address (.inr r) :=
    congrArg Sum.inr loc
  refine ⟨fun e => e.loaded,?_⟩
  intro val
  have rf := (single.matching ok typed addr).mpr (val.trans num)
  have rel : (cutP).release (.inr (Pulse.source v r)) := ⟨prior,wr⟩
  have scope : (cutP).scopeCompatible (.inr (Pulse.source v r)) (.inr r) :=
    ⟨prior,live,loc⟩
  have causal : T.cause (.inr (Pulse.source v r)) (.inr r) := by
    rw [← rf] at rel scope ⊢
    exact ok.directSyncCausal typed rel ⟨live,read⟩ scope
  exact ⟨typed,_root_.W2.Mask.wr.mpr ⟨prior,Pulse.wr.mpr wr⟩,addr,causal,rf,val,num.symm⟩

theorem Relay.forced (flow : Relay z p H Y a w r b value) (ok : Consistent prog T) :
    Passing prog T (.inl a) (.inr w) (.inr r) (.inl b) value ↔
      T.readValue (.inr r) = value :=
  flow.here.forced (distinct flow.here.release) ok

theorem Relay.forcedAt (flow : Relay z p H Y a w r b value) (ok : Consistent cutP T) :
    Passing cutP T (.inl a) (.inr w) (.inr r) (.inl b) value ↔
      Live z p k b ∧ T.readValue (.inr r) = value := by
  refine ⟨fun e => ⟨e.used.2.1,e.exactRead.loaded⟩,?_⟩
  rintro ⟨target,num⟩
  have path := (flow.through k).mpr target
  exact (path.forced (distinct (z := z) (p := p) (H := H) flow.here.release).restrict ok).mpr num

#assert_proof_axioms synced
#assert_proof_axioms Passing.forced
#assert_proof_axioms distinct
#assert_proof_axioms restoreAt
#assert_proof_axioms Relay.forced
#assert_proof_axioms Relay.forcedAt
#print axioms Relay.forcedAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
