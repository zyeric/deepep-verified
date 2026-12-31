import NWQueue

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F Q)
open SourceOrder SourceNative

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "frame0" => W2.Full.framed fit h done cells0
local notation "E0" => Carrier model0 p ⊕ Pulse.Node
local notation "Live0" => Live model0 p k
local notation "dataP" f:arg => _root_.W2.Mask.program
  (added model0 p (Join.guarded u h.cold p n) f) (Live model0 p k)
local notation "mixedP" f:arg => _root_.W2.Mask.program
  (WireBridge.code model0 p f) (WireBridge.slice model0 p k)

/-- No nonempty PO/private-signal path can have this fetch as its end. -/
theorem noGivenPathAtFetch {H : Checks p → (model0).source.g.E}
    {d : D} (x : Visit v d n) (f : F) {a : Carrier model0 p} :
    ¬ Chain (Given (dataP H)) a (.inl (queueRead model0 x.row f)) := by
  have site := queueSite u fit h done H x f
  have noStep (b : Carrier model0 p) :
      ¬ Given (dataP H) b (.inl (queueRead model0 x.row f)) := by
    rintro (po | sync)
    · exact site.first b po.2.2
    exact site.plain sync.2.2.1.2
  intro path
  rcases path.last with step | ⟨b,_,step⟩
  · exact noStep a step
  exact noStep b step

/-- Every fetch is in the same terminal rank of its local queue.
    Incoming occupied-rank neighbours are independent of the slot and field. -/
theorem fetchNeighborIndependent {q : Q} {valid : q.Valid} (t : Q.Plan valid)
    (a : Q.Ev q) (i j : q.I) (f g : F) :
    SourceTick.Next t a (.fetch i f) ↔ SourceTick.Next t a (.fetch j g) :=
  Iff.rfl

/-- At completion a real row has a common incoming clock neighbour for
    every fetch field. No such edge can be discharged by the given PO and
    private synchronization of the existing cut program. -/
theorem fetchNeedsClock {H : Checks p → (model0).source.g.E}
    (fixed0 : OnGraph model0) (le : n ≤ k) {d : D} (x : Visit v d n) :
    ∃ a, ∀ f, SourceNative.Neighbor u fit h done a (queueRead model0 x.row f) ∧
      Needed u fit h done p H k a (queueRead model0 x.row f) := by
  obtain ⟨i,_,_,where0,_⟩ := entry model0 x.row
  let plan := SourceNative.clockOf u fit h done d i.1 x.row.r
  have path : Chain (SourceTick.Next plan) (.emit i.2 .domain) (.fetch i.2 .domain) :=
    SourceTick.viaNext plan (rel := Chain (SourceTick.Next plan))
      (fun _ _ _ => Chain.join) (fun _ _ => Chain.edge) _ _ (clockEmitBeforeFetch plan i.2 i.2 .domain .domain)
  have last : ∃ j, SourceTick.Next plan j (.fetch i.2 .domain) := by
    rcases path.last with step | ⟨j,_,step⟩
    · exact ⟨_,step⟩
    exact ⟨j,step⟩
  obtain ⟨j,next⟩ := last
  let a := putBack u fit h done ⟨.queue d i.1 x.row.r,j⟩
  have live := (Join.full_iff fixed0 p k).mpr le
  refine ⟨a,fun f => ?_⟩
  obtain ⟨_,fetch,_,_,_,_⟩ := bothReads model0 x.row where0 f
  have step : SourceNative.Neighbor u fit h done a (queueRead model0 x.row f) :=
    ⟨d,i.1,x.row.r,j,.fetch i.2 f,
      (fetchNeighborIndependent plan j i.2 i.2 .domain f).mp next,rfl,fetch⟩
  exact ⟨step,live _,live _,.inl step,noGivenPathAtFetch u fit h done x f⟩

/-- The linked ingress obligation starts exactly when the fill is live.
    The graph retaining only given data order has legal restrictions and
    loses the edge, so it cannot be excluded as a given path. -/
theorem linkedIngressNeeded
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) {d : D} (x : Visit v d n)
    (j : (Consumer.plan b0 d).Event x.row.r)
    (link : DLayout.RowLink v n d x.row.r (Consumer.plan b0 d) x.row.item j)
    (byte : Fin 1584) (f : F) :
    Needed u fit h done p H k (((model0).placed.received d).ingress j byte)
      ((model0).source.write d x.row f) ↔ x.clock.copy < k := by
  have full := SourceCells.ingress u fit h done g x j link byte f
  have rai := (W2.Full.exactEdges fit h done cells0 (frame0).edge).mp
    (fun _ _ e => e) d x.row j link byte f f
  have leastValid := ((SourceOrder.eligible g).2.2.2.2 k).2
  constructor
  · intro needed
    exact ((g.visits d x).dates (.fill f) k).mp needed.2.1
  · intro tick
    have active := (full.2.1 k).mpr tick
    refine ⟨active.1,active.2.1,.inr rai.1,?_⟩
    intro given
    exact full.2.2.2.2.2 ((fromGiven leastValid given).2.2)

#assert_proof_axioms noGivenPathAtFetch
#assert_proof_axioms fetchNeighborIndependent
#assert_proof_axioms fetchNeedsClock
#assert_proof_axioms linkedIngressNeeded
#print axioms linkedIngressNeeded
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
