import TailFlow

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
  {m : Group} {xs : List Entry} {ops : Entry → Prehead.Scan}

abbrev inspectAt (f : Forward m p e) (r : Peer) (q : Nat) :=
  f.atPC r 0 (4*q+2)

-- One stream, one epoch. Counters, control and reads for all cells use
-- the very same program and execution, including cause, coherence and RF.
structure Run (f : Forward m p e) (back : Return m xs p e)
    (ops : Entry → Prehead.Scan) where
  shared : Shared p e f back ops
  ok : Consistent p e
  small : Bounded xs
  valid : Reached m.count xs ops f.offers
  folded : Minimum m.count xs ops
  room : Admitted m xs
  size : (m.rows 0).length = m.count
  tail : Tail m.count p
  pass : ∀ r q, q < m.count → tail.passes e r q
  transfer : ∀ r q, q < m.count → Crossing p e (tail.poll r q) (inspectAt f r q)
  -- A common order of cuts, not a device clock. Only needed for
  -- importing proxy data, not the generic read or the reverse proof.
  stamp : E → Nat
  mono : ∀ {a b}, e.cause a b → stamp a < stamp b

variable {f : Forward m p e} {back : Return m xs p e}

-- One uniformly sized projected location per physical slot. Independent
-- cells may use different writing lanes but share the credit and the poll.
structure Cell (x : Run f back ops) (t : Return m xs p e) : Prop where
  issue : t.issue = back.issue
  poll : t.poll = back.poll
  credit : t.credit = back.credit
  typed : ∀ q, q < m.count → p.access (t.replace q) = .write ∧ ¬ p.initializes (t.replace q)
  land : ∀ q, q < m.count → Landing p e q (t.replace q) (x.tail.signal (q/2))
  writersAt : ∀ q, q < m.count → ∀ w, p.access w = .write →
    p.address w = p.address (t.replace q) → p.initializes w ∨
      ∃ i, i < m.count ∧ i % 4 = q % 4 ∧ w = t.replace i

variable {x : Run f back ops} {t : Return m xs p e}

namespace Cell
variable (c : Cell x t)
include c

theorem acquired (r : Peer) (q : Nat) (lt : q < m.count) :
    e.cause (t.replace q) (x.tail.poll r q) :=
  x.ok.causeTrans ((c.land q lt).ordered x.ok) (x.tail.ordered x.ok r q lt (x.pass r q lt))

theorem inspectAfter (r : Peer) (q : Nat) (lt : q < m.count) :
    e.cause (t.replace q) (inspectAt f r q) :=
  x.ok.causeTrans (c.acquired r q lt) ((x.transfer r q lt).ordered x.ok)

-- Rebuild the Shared projection with the identical publication and
-- scanner sites. No assumption that the storage writers coincide.
def shared : Shared p e f t ops where
  cell := x.shared.cell
  load := x.shared.load
  reads := by
    intro a ha r
    rw [c.issue]
    exact x.shared.reads a ha r
  writers := x.shared.writers
  release := x.shared.release
  cta := x.shared.cta

theorem protects : Protected t f :=
  close f t c.shared x.ok x.small x.valid x.folded x.room

theorem later (r : Peer) (q j : Nat) (lt : q < j) (same : q % 4 = j % 4)
    (bound : j < m.count) {u : E} (use : f.actual r q u) : e.cause u (t.replace j) :=
  (c.protects 0 r q ⟨j,by rwa [x.size]⟩ lt same u use).1

-- Ordering the writes to a reused byte needs no hit at all: every
-- forwarder inspects metadata, even on the all-miss path.
theorem earlier (i q : Nat) (lt : i < q) (same : i % 4 = q % 4) (bound : q < m.count) :
    e.cause (t.replace i) (t.replace q) :=
  x.ok.causeTrans (c.inspectAfter 0 i (Nat.lt_trans lt bound))
    (c.later 0 i q lt same bound (.inl ⟨Nat.lt_trans lt bound,rfl⟩))

theorem candidates (r : Peer) (q : Nat) (lt : q < m.count)
    {u : E} (use : f.actual r q u) (addr : p.address u = p.address (t.replace q))
    (w : E) (wr : p.access w = .write) (eq : p.address w = p.address u) :
    w = t.replace q ∨ e.coherence w (t.replace q) ∨ e.cause u w := by
  have same := eq.trans addr
  obtain ⟨wc,nc⟩ := c.typed q lt
  rcases c.writersAt q lt w wr same with init | ⟨i,hi,slot,rfl⟩
  · exact .inr (.inl (x.ok.initializationCoherent wr wc same init nc))
  rcases Nat.lt_trichotomy i q with old | equal | newer
  · exact .inr (.inl (x.ok.causalWritesCoherent wr wc same (c.earlier i q old slot lt)))
  · exact .inl (congrArg t.replace equal)
  · exact .inr (.inr (c.later r q i newer slot.symm hi use))

end Cell

def Exact (p : Program E A Nat) (e : Execution E Nat) (read store : E) :=
  e.readsFrom read = store ∧ e.readValue read = p.writeValue store

structure Metadata (x : Run f back ops) extends Cell x back where
  addr : ∀ r q, q < m.count → p.address (inspectAt f r q) = p.address (back.replace q)

namespace Metadata
variable (md : Metadata x)
include md

theorem exactRead (r : Peer) (q : Nat) (lt : q < m.count) :
    Exact p e (inspectAt f r q) (back.replace q) := by
  have rd := f.maskRead r q lt
  have rf := x.ok.readsFromUnique rd (md.toCell.inspectAfter r q lt)
    (md.toCell.candidates r q lt (.inl ⟨lt,rfl⟩) (md.addr r q lt))
  exact ⟨rf,(x.ok.valueAgreement rd).trans (congrArg p.writeValue rf)⟩

theorem active {a : Entry} (ha : a ∈ xs) (r : Peer) (j : Fin (m.rows 0).length)
    (sample : (m.rows 0)[j].head = a.2.1) :
    ∃ k, ops a r = some k ∧ a.2.1 ≤ k ∧ k ≤ j.val := by
  have size : j.val < m.count := x.size ▸ j.isLt
  exact frontier f back x.shared x.ok x.small x.valid x.folded ha 0 r j sample size
    (.inl (md.exactRead r j.val size).1)

end Metadata

-- No generic program-order edge from issuing an async copy to its
-- memory operations. Use an explicit issuer import and serialization.
structure Import (x : Run f back ops) (r : Peer) (q : Nat) (u : E) where
  fence : E
  issue : E
  afterMask : p.programOrder (inspectAt f r q) fence
  beforeCopy : p.programOrder fence issue
  lookup : Lookup
  observed : lookup.observed = x.stamp (x.tail.poll r q)
  issued : lookup.issued = x.stamp issue
  served : lookup.served = x.stamp u
  well : lookup.wellFormed
  -- Hardware contract for a reused line at this matching proxy fence.
  refresh : lookup.reuse = true → x.stamp fence ≤ lookup.validated
  serial : SerialAt e x.stamp u lookup

theorem Import.valid {r : Peer} {q : Nat} {u : E}
    (v : Import x r q u) (lt : q < m.count) : v.lookup.observed ≤ v.lookup.validated := by
  have left := x.ok.causeTrans ((x.transfer r q lt).ordered x.ok)
    (x.ok.programOrderCausal v.afterMask)
  apply Lookup.sufficient v.well
  exact .inr ⟨x.stamp v.fence,by rw [v.observed]; exact Nat.le_of_lt (x.mono left),
    by rw [v.issued]; exact x.mono (x.ok.programOrderCausal v.beforeCopy),v.refresh⟩

theorem payloadExact (c : Cell x t) (r : Peer) (q : Nat) (lt : q < m.count)
    {u : E} (use : f.payload r q u) (rd : p.access u = .read)
    (addr : p.address u = p.address (t.replace q)) (v : Import x r q u) :
    Exact p e u (t.replace q) := by
  have byPoll : x.stamp (t.replace q) ≤ v.lookup.observed := by
    rw [v.observed]
    exact Nat.le_of_lt (x.mono (c.acquired r q lt))
  have notOld := excludeOlder v.serial (Nat.le_trans byPoll (v.valid lt))
  apply current x.ok rd notOld
  intro w wr same
  rcases c.candidates r q lt (.inr use) addr w wr same with eq | old | newer
  · exact .inl eq
  · exact .inr (.inl old)
  · exact .inr (.inr (x.ok.noFutureSource rd newer))

#assert_proof_axioms Cell.protects
#assert_proof_axioms Cell.candidates
#assert_proof_axioms Metadata.exactRead
#assert_proof_axioms Metadata.active
#assert_proof_axioms Import.valid
#assert_proof_axioms payloadExact
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
