import NvlSlots

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

-- The receiver runs exactly one X transfer per NVL hit, not per
-- source batch. No scales for these inputs. The second barrier has
-- its own state; matching ordinals do not identify barrier addresses.
def rxState (early : Nat → Bool) (j : Nat) :=
  (Phase.prefixAt 1536 early j).getD {}

theorem rxStep (early : Nat → Bool) (j : Nat) :
    (rxState early j).bar.generation = j ∧
    Phase.hit 1536 (List.finRange 1536) (early j) (rxState early j) =
      some (rxState early (j+1)) ∧ (rxState early (j+1)).previous = some j := by
  simp only [rxState,Phase.prefixAt_ok,Option.getD_some]
  exact ⟨rfl,Phase.success (List.nodup_finRange 1536) List.length_finRange (early j) j,rfl⟩

structure Channel (n : Nat) (p : Program E A Nat) (e : Execution E Nat) where
  queue : Queue n p e
  send : GroupEnd p e
  recv : GroupEnd p e
  stamp : E → Nat
  mono : ∀ {a b}, e.cause a b → stamp a < stamp b
  exportAt : Nat → E
  beforePost : ∀ j, j < n → p.programOrder (send.wait j) (exportAt j) ∧
    p.programOrder (exportAt j) (queue.signal (queue.batch j))
  -- Forwarder polls before selecting a source. The issuer's own
  -- global fence also precedes the outbound store.
  reserve : Nat → E
  emit : Nat → E
  reuse : ∀ j, 4 ≤ j → j < n → p.programOrder (queue.poll j) (reserve j) ∧
    p.programOrder (reserve j) (emit j)
  tx : Nat → E
  ready : Nat → E
  early : Nat → Bool
  -- The mapping supplies the completion edge of the observed phase,
  -- rather than the desired ticket's edge.
  resume : ∀ j, j < n → ∀ g, (rxState early (j+1)).previous = some g →
    e.cause (tx g) (ready j)
  commit : ∀ j, j < n → p.programOrder (ready j) (recv.commit j)
  -- The same batch's post-wait rendezvous before publishing head.
  join : ∀ q h, q < h → queue.paid h → h ≤ n → Crossing p e (recv.wait q) (queue.ack h)
  gate : Nat → E
  issue : Nat → E
  incoming : ∀ q, q < n → p.programOrder (queue.observe q) (gate q) ∧ p.programOrder (gate q) (issue q)

variable {a : Channel n p e}

theorem Channel.waited (a : Channel n p e) (j : Nat) (hj : j < n) :
    e.cause (a.tx j) (a.ready j) :=
  a.resume j hj j (rxStep a.early j).2.2

#assert_proof_axioms Channel.waited

structure Slot (a : Channel n p e) extends Versions n 4 p where
  drain : ∀ q, q < n → e.cause (put q) (a.send.wait q)
  -- Proxy order for a generic credit observation followed by a
  -- destination write. No edge from issue to inbound async reads.
  overwrite : ∀ j, 4 ≤ j → j < n →
    p.programOrder (a.queue.poll j) (a.reserve j) → p.programOrder (a.reserve j) (a.emit j) →
    e.cause (a.queue.poll j) (put j)

namespace Slot
variable (c : Slot a) (ok : Consistent p e)
include ok

theorem arrived (q : Nat) (hq : q < n) : e.cause (c.put q) (a.queue.observe q) := by
  obtain ⟨exported,po⟩ := a.beforePost q hq
  exact ok.causeTrans (c.drain q hq) (ok.causeTrans (ok.programOrderCausal exported)
    (ok.causeTrans (ok.programOrderCausal po) (a.queue.acquired ok q hq)))

def Retired (a : Channel n p e) (q : Nat) (u : E) :=
  ∀ h, q < h → a.queue.paid h → h ≤ n → e.cause u (a.queue.ack h)

theorem protect {q : Nat} {u : E} (done : Retired a q u)
    (j : Nat) (lt : q < j) (same : q%4 = j%4) (hj : j < n) : e.cause u (c.put j) := by
  obtain ⟨h,paid,old,le,edge⟩ := a.queue.reused ok q j lt same hj
  have wrap : 4 ≤ j := by omega
  obtain ⟨l,r⟩ := a.reuse j wrap hj
  exact ok.causeTrans (done h old paid (by omega)) (ok.causeTrans edge (c.overwrite j wrap hj l r))

theorem older (q : Nat) (hq : q < n) (i : Nat) (lt : i < q) (same : i%4 = q%4) :
    e.cause (c.put i) (c.put q) :=
  ok.causeTrans (c.arrived ok i (by omega)) (c.protect ok (q:=i)
    (fun h l paid b => ok.programOrderCausal (a.queue.submit i h l paid b)) q lt same hq)

-- All lanes read metadata, some lanes also read top-k fields.
structure Generic (a : Channel n p e) (c : Slot a) (q : Nat) (u : E) : Prop where
  read : p.access u = .read
  addr : p.address u = p.address (c.put q)
  arrive : Crossing p e (a.queue.observe q) u
  leave : ∀ h, q < h → a.queue.paid h → h ≤ n → Crossing p e u (a.queue.ack h)

theorem genericRead (q : Nat) (hq : q < n) {u : E} (access : Generic a c q u) :
    Exact p e u (c.put q) := by
  have done : Retired a q u := fun h lt paid hn => (access.leave h lt paid hn).ordered ok
  have rf := ok.readsFromUnique access.read
    (ok.causeTrans (c.arrived ok q hq) (access.arrive.ordered ok))
    (c.toVersions.classify ok q hq access.addr (c.older ok q hq) (c.protect ok done))
  exact ⟨rf,(ok.valueAgreement access.read).trans (congrArg p.writeValue rf)⟩

-- This is a second proxy lookup, independent of the corresponding
-- lookup in the forwarder, with a different validation point.
structure Async (a : Channel n p e) (c : Slot a) (q : Nat) (u : E) where
  read : p.access u = .read
  addr : p.address u = p.address (c.put q)
  notify : e.cause u (a.tx q)
  view : Lookup
  observed : view.observed = a.stamp (a.queue.observe q)
  issued : view.issued = a.stamp (a.issue q)
  served : view.served = a.stamp u
  well : view.wellFormed
  refresh : view.reuse = true → a.stamp (a.gate q) ≤ view.validated
  serial : SerialAt e a.stamp u view

theorem asyncRead (q : Nat) (hq : q < n) {u : E} (v : Async a c q u) :
    Exact p e u (c.put q) ∧ Retired a q u := by
  have done : Retired a q u := by
    intro h lt paid hn
    have order := ok.causeTrans (ok.programOrderCausal (a.commit q hq))
      (ok.programOrderCausal (a.recv.order q))
    exact ok.causeTrans v.notify (ok.causeTrans (a.waited q hq)
      (ok.causeTrans order ((a.join q h lt paid hn).ordered ok)))
  obtain ⟨l,r⟩ := a.incoming q hq
  have fresh := Lookup.sufficient v.well (.inr ⟨a.stamp (a.gate q),
    by rw [v.observed]; exact Nat.le_of_lt (a.mono (ok.programOrderCausal l)),
    by rw [v.issued]; exact a.mono (ok.programOrderCausal r),v.refresh⟩)
  have byPoll : a.stamp (c.put q) ≤ v.view.observed := by
    rw [v.observed]; exact Nat.le_of_lt (a.mono (c.arrived ok q hq))
  refine ⟨current ok v.read (excludeOlder v.serial (Nat.le_trans byPoll fresh)) ?_,done⟩
  intro w wr eq
  rcases c.toVersions.classify ok q hq v.addr (c.older ok q hq) (c.protect ok done) w wr eq with
    id | old | future
  · exact .inl id
  · exact .inr (.inl old)
  · exact .inr (.inr (ok.noFutureSource v.read future))

#assert_proof_axioms protect
#assert_proof_axioms genericRead
#assert_proof_axioms asyncRead
end Slot
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
