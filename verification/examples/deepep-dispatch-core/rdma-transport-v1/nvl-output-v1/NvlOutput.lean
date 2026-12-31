import NvlScatter

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer} {cached : Bool}

variable {x : Origins p L cached} {f : Frame x r}

structure Flow (f : Frame x r) where
  snap : Snapshot f
  service : Fin 1536 → Nat → E
  get : ∀ b j, j < (L.jobs r).length → Slot.Async f.a (f.wire (byte cached b)).slot j (service b j)
  tile : ∀ b, Tile (L.jobs r).length p e f.a.recv (service b) f.a.tx f.a.ready
    (fun j => snap.write j b)
  post : Nat → E
  same : ∀ b, (tile b).emit = post ∧ (tile b).reissue = f.a.issue
  -- Order of the producer of successive outstanding mbarrier phases.
  newIssue : ∀ j, j+1 < (L.jobs r).length →
    p.programOrder (f.a.ready j) (f.a.issue (j+1))
  started : ∀ b j, j < (L.jobs r).length → f.a.stamp (f.a.issue j) < f.a.stamp (service b j)

namespace Flow
variable (h : Flow f)

-- Five separate reads-from identities for one byte. Adjacent copy
-- legs carry values. They are not modeled as reads of the same cell.
structure Linked (j : Nat) (b : Fin 1536) : Prop where
  rdma : Exact p e (x.fetch r (byte cached b) j) (x.original r (byte cached b) j)
  forward : let t := (f.wire (byte cached b)).tile
    Exact p e (t.take j) (t.shared.put j)
  nvl : Exact p e (h.service b j) ((f.wire (byte cached b)).slot.put j)
  receiver : Exact p e ((h.tile b).take j) ((h.tile b).shared.put j)
  output : Exact p e (h.snap.read (f.row j) b) (h.snap.write j b)
  value : e.readValue (h.snap.read (f.row j) b) = p.writeValue (x.original r (byte cached b) j)
  retired : Slot.Retired f.a j (h.service b j)
  reuse : ∀ k, j < k → j%4 = k%4 → k < (L.jobs r).length →
    e.cause (h.service b j) ((f.wire (byte cached b)).slot.put k)
  target : e.cause (h.snap.write j b) (f.a.recv.wait j)

theorem linked (api : e.cause h.snap.finish h.snap.start) (j : Nat) (hj : j < (L.jobs r).length)
    (b : Fin 1536) : h.Linked j b := by
  let d := f.wire (byte cached b)
  obtain ⟨rd,first,dep⟩ := d.deposit f.ok j hj
  obtain ⟨nv,safe⟩ := d.slot.asyncRead f.ok j hj (h.get b j hj)
  obtain ⟨second,stored,done⟩ := (h.tile b).relay f.ok f.a.waited j hj
  have out := h.snap.exactOutput api j hj b done
  exact ⟨rd,first,nv,second,out,out.2.trans (stored.trans (nv.2.trans dep)),safe,
    d.slot.protect f.ok safe,done⟩

theorem sequential (j : Nat) (hj : j+1 < (L.jobs r).length) (b c : Fin 1536) :
    f.a.stamp (h.service b j) < f.a.stamp (h.service c (j+1)) := by
  have lt : j < (L.jobs r).length := by omega
  have edge := f.ok.causeTrans (h.get b j lt).notify
    (f.ok.causeTrans (f.a.waited j lt) (f.ok.programOrderCausal (h.newIssue j hj)))
  exact Nat.lt_trans (f.a.mono edge) (h.started c _ hj)

structure Delivered : Prop where
  upstream : ∀ s, (x.z s).Result
  origin : ∀ j (hj : j < (L.jobs r).length),
    let z := (L.jobs r)[j]
    f.row j = f.base z.1 + (Device.routed (traces (offers z.1 r) 0).flatten).idxOf z.2
  distinct : ∀ i j, i < (L.jobs r).length → j < (L.jobs r).length → f.row i = f.row j → i = j
  phase : ∀ j (hj : j < (L.jobs r).length),
    let z := (L.jobs r)[j]
    L.observed z.1 r z.2 = j ∧ (rxState f.a.early (j+1)).previous = some j ∧
      e.cause (f.a.tx j) (f.a.ready j)
  credit : ∀ j, 4 ≤ j → j < (L.jobs r).length →
    ∃ k, k ≤ j ∧ j < k+4 ∧ e.readsFrom (f.a.queue.poll j) = f.a.queue.ack k ∧
      p.release (f.a.queue.ack k)
  ordered : ∀ j, j+1 < (L.jobs r).length → ∀ b c,
    f.a.stamp (h.service b j) < f.a.stamp (h.service c (j+1))
  bytes : ∀ j, j < (L.jobs r).length → ∀ b, h.Linked j b

theorem close (api : e.cause h.snap.finish h.snap.start) : h.Delivered := by
  refine ⟨fun s => (x.z s).closeStream,f.routed,fun _ _ hi hj => f.unique hi hj,?_,?_,
    h.sequential,h.linked api⟩
  · intro j hj
    exact ⟨(L.indexed r ⟨j,hj⟩).2,(rxStep f.a.early j).2.2,f.a.waited j hj⟩
  · intro j wrap hj
    obtain ⟨k,_,le,room,rf,_,rel,_⟩ := f.a.queue.funded f.ok j wrap hj
    exact ⟨k,le,room,rf,rel⟩

-- Specialize the previous API handoff using that module's event
-- universe, with all internal writes still present in this execution.
open N9.Handoff.Output in
theorem viaRoute {p : Graph} {e : Obs} {pc : Fin 2 → Peer → Lane → Nat → Event}
    {L : Ledger e offers pc} {x : Origins p L cached} {f : Frame x r}
    (flow : Flow f) (api : N9.Handoff.Output.Route e flow.snap.finish flow.snap.start) :
    flow.Delivered := flow.close (api.ordered f.ok)

#assert_proof_axioms rxStep
#assert_proof_axioms linked
#assert_proof_axioms close
#assert_proof_axioms viaRoute
end Flow
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
