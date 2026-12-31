import RdmaFlow

namespace N9.Handoff.Cache.Fixed.Rdma
open CommVerify CommVerify.Transport CommVerify.Readers

/-- A completed minimum scan and its reverse AMO. The pre-scan
invariant refers to each reader's contiguous completed prefix. -/
structure Grant (ts : List Ticket) (key : Transport.Queue) (r : Fin 8) where
  done : Fin 8 → Nat
  pre : Credit 8
  post : Credit 8
  safe : pre.Sound ts.length done
  update : pre.coordinate .minimum 2 .finish = some post
  advanced : pre.head < post.head
  amo : Work
  route : amo.queue = key
  sent : Nat
  flag : Nat
  causal : sent ≤ flag
  -- The one reader whose events this ticket list projects.
  finished : ∀ q : Fin ts.length, q.val < done r → ts[q].finish < sent

variable {ts : List Ticket} {key : Transport.Queue} {r : Fin 8}
theorem Grant.safeCut (a : Grant ts key r) (q : Fin ts.length) (covered : q.val < a.post.head) :
    ts[q].finish < a.sent :=
  a.finished q (Nat.lt_of_lt_of_le covered (returned a.safe (by decide) a.update (Nat.le_refl _) r))

/-- Distinguish an unreleased terminal ticket from a credit the sender
can actually observe. Returned is the earliest covering issue, not the
completion of the NIC's capture. The sample may lag a newer update. -/
structure Control (ts : List Ticket) (key : Transport.Queue) (r : Fin 8) where
  grants : List (Grant ts key r)
  localOrder : ∀ q : Fin ts.length, q.val < ts[q].head + 4 ∧
    ts[q].admit < ts[q].post ∧ ts[q].post < ts[q].acquire ∧ ts[q].acquire < ts[q].finish
  boundary : ∀ q : Fin ts.length,
    (∃ a ∈ grants, q.val < a.post.head ∧ ts[q].returned = a.sent) ∨
    ((∀ a ∈ grants, a.post.head ≤ q.val) ∧ ts[q].finish < ts[q].returned)
  first : ∀ a ∈ grants, ∀ q : Fin ts.length, q.val < a.post.head → ts[q].returned ≤ a.sent
  sample : ∀ j : Fin ts.length, ts[j].head = 0 ∨
    ∃ a ∈ grants, ∃ raw, ts[j].head = low raw ∧ low raw = a.post.head % 4294967296 ∧
      a.post.head < 2147483648 ∧ a.flag < ts[j].admit

theorem Control.checked (p : Control ts key r) : Check ts := by
  constructor
  · intro q
    obtain ⟨a,b,c,d⟩ := p.localOrder q
    refine ⟨a,b,c,d,?_⟩
    rcases p.boundary q with ⟨g,_,inside,eq⟩ | terminal
    · rw [eq]
      exact g.safeCut q inside
    · exact terminal.2
  · intro q j beyond
    rcases p.sample j with zero | ⟨g,m,raw,read,word,small,early⟩
    · omega
    rw [read,word,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))] at beyond
    exact Nat.lt_of_le_of_lt (p.first g m q beyond) (Nat.lt_of_le_of_lt g.causal early)

theorem reuse {s d c : Fin 2} {cached : Bool} {input : Nat → Packet}
    (u : Link s d c ts cached input)
    (p : Control ts (reverseHead s d c u.width u.epoch) r)
    (q j : Fin ts.length) (b : Fin (extent cached))
    (lt : q.val < j.val) (slot : q.val % 4 = j.val % 4) :
    (u.src.view q b).served < ts[j].admit ∧ ts[q].finish < ts[j].admit :=
  u.safeOverwrite p.checked q j b lt slot

/-- To reuse the allocation across invocations, every old effect which
might touch it (including late head writes) must have a covering quiet.
The separate join accounts for readers which do not issue network work. -/
structure Drain (f : Fabric) (resetCut : Nat) where
  old : Work → Nat → Prop
  visible : ∀ w home, old w home → Covered f w home
  joined : ∀ w home, old w home →
    ∃ q : Quiet, q.drained f ∧ w.queue = q.queue ∧ w.seq < q.upto ∧ q.ack < resetCut
  lastReader : Nat
  stopped : lastReader < resetCut

theorem clean {f : Fabric} {cut : Nat} (p : Drain f cut) (mem : Nat → Nat) :
    (∀ w home, p.old w home → home < cut) ∧ p.lastReader < cut ∧
    (∀ b, b < 4 * controls .rdma →
      clear .rdma true mem (beginCtl .rdma true + b) = 0) ∧
    ∀ i q b, i < queues .rdma → b < extent true →
      clear .rdma true mem (index .rdma true i q b) = mem (index .rdma true i q b) := by
  refine ⟨?_,p.stopped,reset .rdma mem,retained .rdma mem⟩
  intro w home old
  obtain ⟨q,drained,same,prior_,join⟩ := p.joined w home old
  exact beforeReset drained ⟨same,prior_⟩ (p.visible w home old) join

#assert_proof_axioms Control.checked
#assert_proof_axioms reuse
#assert_proof_axioms clean
end N9.Handoff.Cache.Fixed.Rdma
