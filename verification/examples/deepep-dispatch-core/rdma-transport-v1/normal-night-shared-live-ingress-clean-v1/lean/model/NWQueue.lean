import NWClock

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

/-- At completion every data endpoint is live, so adjacent occupied ranks
    imply every comparable pair of the same local queue. Frame edges are
    irrelevant to this step. -/
theorem queueClocksAtCompletion
    {H : Checks p → (model0).source.g.E} {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (ok : Consistent (dataP H) Z)
    (clock : ClockNeighborsAt u fit h done p k Z) (le : n ≤ k)
    {a b : (model0).source.g.E} (pair : SourceNative.Queue u fit h done a b) :
    Z.cause (.inl a) (.inl b) := by
  obtain ⟨d,c,r,i,j,lt,rfl,rfl⟩ := pair
  have live := (Join.full_iff fixed0 p k).mpr le
  let loc (e : Q.Ev ((Consumer.plan b0 d).q c r)) :=
    (Sum.inl (putBack u fit h done ⟨.queue d c r,e⟩) : Carrier model0 p)
  exact SourceTick.viaNext (SourceNative.clockOf u fit h done d c r)
    (rel := fun a b => Z.cause (loc a) (loc b))
    (fun _ _ _ => ok.causeTrans) (fun a b step => clock d c r a b (live _) (live _) step) i j lt

/-- In a queue plan all emits precede all fetches, across fields and
    even across different slots. This is the plan's serial clock. -/
theorem clockEmitBeforeFetch {q : Q} {valid : q.Valid} (t : Q.Plan valid)
    (i j : q.I) (f g : F) : t.lt (.emit i f) (.fetch j g) :=
  .inl (Nat.lt_succ_of_le (valid.partition i).2.1)

/-- The write and fetch at an actual output row are in the same selected
    queue component and at the same real plan position. -/
theorem linkedEmitFetch {d : D} (x : Direct.Row v d n) (f g : F) :
    SourceNative.Queue u fit h done (((model0).source.m d).writer x (.output f))
      (queueRead model0 x g) := by
  obtain ⟨i,_,_,where0,_⟩ := entry model0 x
  obtain ⟨_,_,emit,_,_,_⟩ := bothReads model0 x where0 f
  obtain ⟨_,fetch,_,_,_,_⟩ := bothReads model0 x where0 g
  exact ⟨d,i.1,x.r,.emit i.2 f,.fetch i.2 g,
    clockEmitBeforeFetch (SourceNative.clockOf u fit h done d i.1 x.r) i.2 i.2 f g,
    emit,fetch⟩

/-- Combined with actual endpoint identities, the adjacent clock provider
    suffices for the queue observation edge for each field. -/
theorem queueOrderOfClockNeighbors
    {H : Checks p → (model0).source.g.E} {T : Execution E0 Nat}
    (fixed0 : OnGraph model0) (ok : Consistent (mixedP H) T)
    (clock : ClockNeighborsAt u fit h done p k (Fuse.dataPart T)) :
    QueueOrder u fit h done p k T := by
  intro le d x f
  exact queueClocksAtCompletion u fit h done fixed0 (WireBridge.projectAt ok)
    clock le (linkedEmitFetch u fit h done x.row f f)


#assert_proof_axioms queueClocksAtCompletion
#assert_proof_axioms clockEmitBeforeFetch
#assert_proof_axioms linkedEmitFetch
#assert_proof_axioms queueOrderOfClockNeighbors
#print axioms queueOrderOfClockNeighbors
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
