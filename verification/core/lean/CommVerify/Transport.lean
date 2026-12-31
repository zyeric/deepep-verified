import CommVerify.ProxySnapshot
import CommVerify.Readers

/-!
Optional transport contracts. Cuts are ordinals in one execution order.
A queue number is physical and scoped to its endpoints and incarnation.
All sequence numbers below are unwrapped. Mapping an implementation's
counters, address translations and visibility domains is a caller duty.
-/
namespace CommVerify.Transport
open EventGraph ProxySnapshot Readers

structure Queue where
  src : Nat
  dst : Nat
  qp : Nat
  epoch : Nat
  deriving DecidableEq, Repr

structure Work where
  queue : Queue
  seq : Nat
  deriving DecidableEq, Repr

/-- One contiguous reservation may cover several WQEs. Other operations
can be interposed before the notification, including unrelated credits. -/
structure Segment where
  first : Work
  count : Nat
  offset : Nat
  deriving DecidableEq, Repr

def Segment.work (s : Segment) : Work := ⟨s.first.queue, s.first.seq + s.offset⟩

def Segment.before (s : Segment) (m : Work) : Prop :=
  s.offset < s.count ∧ s.first.queue = m.queue ∧ s.first.seq + s.count ≤ m.seq

/-- The two frontiers are exclusive. A NIC may have executed a request
without exporting its effect to the target serialization domain. -/
structure Fabric where
  executed : Queue → Nat → Nat
  exported : Queue → Nat → Nat

/-- An observed marker, possibly for a later cumulative prefix. The
consumer need not use the first notification that could release it. -/
structure Notice where
  marker : Work
  flag : Nat
  limit : Nat
  deriving DecidableEq, Repr

def Notice.applied (m : Notice) (f : Fabric) : Prop :=
  m.marker.seq < f.executed m.marker.queue m.flag

/-- The required cross-domain ordering at this particular class of
notification. This is stronger than in-order execution at the NIC. -/
def Notice.fenced (m : Notice) (f : Fabric) : Prop :=
  m.applied f → m.marker.seq ≤ f.exported m.marker.queue m.flag

/-- A single affected byte of a request. No record-level atomicity. -/
def Covered (f : Fabric) (w : Work) (home : Nat) : Prop :=
  ∀ cut, w.seq < f.exported w.queue cut → home ≤ cut

theorem delivery {s : Segment} {m : Notice} {f : Fabric} {home : Nat}
    (order : s.before m.marker) (apply : m.applied f) (drain : m.fenced f)
    (cover : Covered f s.work home) : home ≤ m.flag := by
  apply cover
  unfold Segment.work
  have prior := drain apply
  obtain ⟨a,b,c⟩ := order
  simp only [b]
  omega

/-- A separate, queue-specific cut for retiring old work prior to reset.
The bound must include reservations which have not yet been doorbelled.
Neither local capture nor flag publication provides this cut. -/
structure Quiet where
  queue : Queue
  upto : Nat
  ack : Nat

def Quiet.drained (q : Quiet) (f : Fabric) : Prop :=
  q.upto ≤ f.exported q.queue q.ack

theorem beforeReset {f : Fabric} {q : Quiet} {w : Work} {home reset : Nat}
    (ok : q.drained f) (pending : w.queue = q.queue ∧ w.seq < q.upto)
    (land : Covered f w home) (join : q.ack < reset) : home < reset := by
  apply Nat.lt_of_le_of_lt _ join
  apply land
  rw [pending.1]
  exact Nat.lt_of_lt_of_le pending.2 ok

/-- Cell-addressed slice of an actual event graph. A projection supplies
the full writer universe at the addresses at issue. No RF identity is given. -/
structure Slice (E A : Type) (n k : Nat) where
  p : Program E A Nat
  x : Execution E Nat
  ok : Consistent p x
  write : Fin n → Fin k → E
  read : Fin n → Fin k → E
  arrival : E → Nat
  view : Fin n → Fin k → Lookup
  writer : ∀ q b, p.access (write q b) = .write ∧ ¬ p.initializes (write q b)
  universeAt : ∀ q b z, p.access z = .write → p.address z = p.address (write q b) →
    p.initializes z ∨ ∃ j t, z = write j t
  -- Serialization respects coherence for writes to the same byte.
  mono : ∀ a b, x.coherence a b → arrival a ≤ arrival b

variable {E A : Type} {n k : Nat} {g : Slice E A n k} {q : Fin n} {b : Fin k}

/-- Separately required for each source DMA read and each target view. -/
structure Access (g : Slice E A n k) (q : Fin n) (b : Fin k) : Prop where
  reader : g.p.access (g.read q b) = .read
  location : g.p.address (g.read q b) = g.p.address (g.write q b)
  serial : SerialAt g.x g.arrival (g.read q b) (g.view q b)
  arrived : g.arrival (g.x.readsFrom (g.read q b)) ≤ (g.view q b).served
  valid : (g.view q b).wellFormed
  fresh : (g.view q b).reuse = false ∨ (g.view q b).imported

def Exact (g : Slice E A n k) (q : Fin n) (b : Fin k) : Prop :=
  g.x.readsFrom (g.read q b) = g.write q b ∧
  g.x.readValue (g.read q b) = g.p.writeValue (g.write q b)

theorem Access.noOld (a : Access g q b) (time : g.arrival (g.write q b) ≤ (g.view q b).observed) :
    ¬ g.x.coherence (g.x.readsFrom (g.read q b)) (g.write q b) :=
  excludeOlder a.serial (Nat.le_trans time (Lookup.sufficient a.valid a.fresh))

theorem writeOrder {j : Fin n} {t : Fin k}
    (addr : g.p.address (g.write q b) = g.p.address (g.write j t))
    (time : g.arrival (g.write q b) < g.arrival (g.write j t)) :
    g.x.coherence (g.write q b) (g.write j t) := by
  have diff : g.write q b ≠ g.write j t := fun e =>
    Nat.ne_of_lt time (congrArg g.arrival e)
  exact (g.ok.coherenceTotal (g.writer q b).1 (g.writer j t).1 addr diff).resolve_right
    (fun back => Nat.not_lt_of_ge (g.mono _ _ back) time)

/-- By the capture/consume cut earlier writers have been superseded.
Future overwrites cannot already have supplied the response. -/
theorem resolve (a : Access g q b)
    (time : g.arrival (g.write q b) ≤ (g.view q b).observed)
    (separate : ∀ j t, g.p.address (g.write j t) = g.p.address (g.write q b) →
      g.write j t = g.write q b ∨
      g.arrival (g.write j t) < g.arrival (g.write q b) ∨
      (g.view q b).served < g.arrival (g.write j t)) :
    Exact g q b := by
  apply current g.ok a.reader (a.noOld time)
  intro z wr addr
  have same := addr.trans a.location
  rcases g.universeAt q b z wr same with init | ⟨j,t,rfl⟩
  · exact .inr (.inl (g.ok.initializationCoherent wr (g.writer q b).1 same init (g.writer q b).2))
  rcases separate j t same with eq | old | later
  · exact .inl eq
  · exact .inr (.inl (writeOrder same old))
  · right; right; intro bad
    have early := a.arrived
    rw [bad] at early
    exact Nat.not_lt_of_ge early later

/-- An observed counter may be stale. Its decoded value must still be
bounded by an authentic update. Returning credit needs all readers,
even those skipped because their retirement was observed. -/
theorem returned {nReaders count chunk sample : Nat}
    {c next : Credit nReaders} {done : Fin nReaders → Nat}
    (safe : c.Sound count done) (positive : 0 < chunk)
    (update : c.coordinate .minimum chunk .finish = some next)
    (authentic : sample ≤ next.head) (r : Fin nReaders) :
    sample ≤ done r :=
  Nat.le_trans authentic ((safe.coordinate positive update).1.headBound r)

#assert_proof_axioms delivery
#assert_proof_axioms beforeReset
#assert_proof_axioms Access.noOld
#assert_proof_axioms writeOrder
#assert_proof_axioms resolve
#assert_proof_axioms returned
end CommVerify.Transport
