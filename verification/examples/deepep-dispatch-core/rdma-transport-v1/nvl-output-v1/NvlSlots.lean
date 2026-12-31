import NvlCredit

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

-- An offset in a uniformly projected array. Modulus one models
-- the single reused shared tile. Four models a channel slot.
structure Versions (n k : Nat) (p : Program E A Nat) where
  put : Nat → E
  typed : ∀ q, q < n → p.access (put q) = .write ∧ ¬p.initializes (put q)
  cover : ∀ q, q < n → ∀ w, p.access w = .write →
    p.address w = p.address (put q) → p.initializes w ∨
      ∃ i, i < n ∧ i % k = q % k ∧ w = put i

variable {k : Nat}

theorem Versions.classify (c : Versions n k p) (ok : Consistent p e)
    (q : Nat) (hq : q < n) {u : E} (addr : p.address u = p.address (c.put q))
    (prior : ∀ i, i < q → i % k = q % k → e.cause (c.put i) (c.put q))
    (later : ∀ j, q < j → q % k = j % k → j < n → e.cause u (c.put j))
    (w : E) (wr : p.access w = .write) (eq : p.address w = p.address u) :
    w = c.put q ∨ e.coherence w (c.put q) ∨ e.cause u w := by
  have same := eq.trans addr
  obtain ⟨wc,nc⟩ := c.typed q hq
  rcases c.cover q hq w wr same with init | ⟨i,hi,slot,rfl⟩
  · exact .inr (.inl (ok.initializationCoherent wr wc same init nc))
  rcases Nat.lt_trichotomy i q with old | equal | newer
  · exact .inr (.inl (ok.causalWritesCoherent wr wc same (prior i old slot)))
  · exact .inl (congrArg c.put equal)
  · exact .inr (.inr (later i newer slot.symm hi))

-- A committed store group drains on the same owner. Source and
-- destination completion are separate primitive obligations.
structure GroupEnd (p : Program E A Nat) (e : Execution E Nat) where
  commit : Nat → E
  wait : Nat → E
  owner : Nat → Nat
  issuer : Nat → Nat
  same : ∀ q, owner q = issuer q
  order : ∀ q, p.programOrder (commit q) (wait q)

structure Bulk (n : Nat) (p : Program E A Nat) (e : Execution E Nat)
    (g : GroupEnd p e) (emit src dst : Nat → E) : Prop where
  member : ∀ q, q < n → p.programOrder (emit q) (g.commit q)
  copy : ∀ q, q < n → p.writeValue (dst q) = e.readValue (src q)
  drain : ∀ q, q < n → p.programOrder (emit q) (g.commit q) →
    g.owner q = g.issuer q → p.programOrder (g.commit q) (g.wait q) →
    e.cause (src q) (g.wait q) ∧ e.cause (dst q) (g.wait q)

theorem Bulk.done {g : GroupEnd p e} {emit src dst : Nat → E}
    (b : Bulk n p e g emit src dst) (q : Nat) (hq : q < n) :
    e.cause (src q) (g.wait q) ∧ e.cause (dst q) (g.wait q) :=
  b.drain q hq (b.member q hq) (g.same q) (g.order q)

-- A successful inbound transaction and the following outbound group.
-- The service read itself has NO incoming program-order edge from issue.
structure Tile (n : Nat) (p : Program E A Nat) (e : Execution E Nat)
    (g : GroupEnd p e) (service tx ready dst : Nat → E) where
  shared : Versions n 1 p
  take : Nat → E
  fill : ∀ q, q < n → p.writeValue (shared.put q) = e.readValue (service q)
  notify : ∀ q, q < n → e.cause (shared.put q) (tx q)
  rd : ∀ q, q < n → p.access (take q) = .read ∧
    p.address (take q) = p.address (shared.put q)
  -- Same CTA async-to-async ordering through the matched waits.
  emit : Nat → E
  ordered : ∀ q, q < n → p.programOrder (ready q) (emit q)
  localView : ∀ q, q < n → e.cause (shared.put q) (ready q) →
    p.programOrder (ready q) (emit q) → e.cause (shared.put q) (take q)
  reissue : Nat → E
  next : ∀ i j, i < j → j < n → p.programOrder (g.wait i) (reissue j)
  localReuse : ∀ i j, i < j → j < n → e.cause (take i) (g.wait i) →
    p.programOrder (g.wait i) (reissue j) → e.cause (take i) (shared.put j)
  out : Bulk n p e g emit take dst

namespace Tile
variable {g : GroupEnd p e} {service tx ready dst : Nat → E}
  (b : Tile n p e g service tx ready dst) (ok : Consistent p e)
  (resume : ∀ q, q < n → e.cause (tx q) (ready q))
include ok resume

theorem visible (q : Nat) (hq : q < n) : e.cause (b.shared.put q) (b.take q) :=
  b.localView q hq (ok.causeTrans (b.notify q hq) (resume q hq)) (b.ordered q hq)

omit ok resume in
theorem safe (i j : Nat) (lt : i < j) (hj : j < n) :
    e.cause (b.take i) (b.shared.put j) :=
  b.localReuse i j lt hj (b.out.done i (Nat.lt_trans lt hj)).1 (b.next i j lt hj)

theorem relay (q : Nat) (hq : q < n) :
    Exact p e (b.take q) (b.shared.put q) ∧
    p.writeValue (dst q) = e.readValue (service q) ∧ e.cause (dst q) (g.wait q) := by
  obtain ⟨rd,addr⟩ := b.rd q hq
  have rf := ok.readsFromUnique rd (b.visible ok resume q hq)
    (b.shared.classify ok q hq addr
      (fun i lt _ => ok.causeTrans (b.visible ok resume i (Nat.lt_trans lt hq)) (b.safe i q lt hq))
      (fun j lt _ hj => b.safe q j lt hj))
  have val := (ok.valueAgreement rd).trans (congrArg p.writeValue rf)
  exact ⟨⟨rf,val⟩,(b.out.copy q hq).trans (val.trans (b.fill q hq)),(b.out.done q hq).2⟩

#assert_proof_axioms Versions.classify
#assert_proof_axioms relay
#assert_proof_axioms safe
end Tile
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
