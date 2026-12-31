import TraceRows

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Trace
open CommVerify.EventGraph Prehead Pack Check

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
  {rs : List Record} {js : Jobs}

-- This trace happens to contain no empty or partially filled forward
-- batches for reader 7. Keep the boundaries and test this; it is not
-- the queue policy on other inputs.
structure Batch where
  source : Fin 2
  lo : Nat
  hi : Nat
  upto : Nat
  ordinal : Nat

def stop (k : Nat) := 2*k + 2
def creditAt (j : Nat) := 2*(j/2) - 2
def refund (n h : Nat) := 0 < h ∧ h % 2 = 0 ∧ h ≤ n

def covers (js : Jobs) (k : Nat) (b : Batch) :=
  b.ordinal = k ∧ b.hi = b.lo + 2 ∧ b.hi ≤ b.upto ∧
  js[2*k]? = some (b.source,b.lo) ∧ js[2*k+1]? = some (b.source,b.lo+1)

instance (js : Jobs) (k : Nat) (b : Batch) : Decidable (covers js k b) := by
  unfold covers; infer_instance

def batched (js : Jobs) (bs : List Batch) (rs : List Record) :=
  js.length = rs.length ∧ 2*bs.length = rs.length ∧
  (∀ z ∈ bs.zipIdx, covers js z.2 z.1) ∧
  (∀ z ∈ rs.zipIdx, z.1.head = creditAt z.2 ∧ z.1.tail = stop (z.2/2))

instance (js : Jobs) (bs : List Batch) (rs : List Record) : Decidable (batched js bs rs) := by
  unfold batched; infer_instance

variable {bs : List Batch}

theorem counters (b : batched js bs rs) (j : Nat) (hj : j < rs.length) :
    rs[j].head = creditAt j ∧ rs[j].tail = stop (j/2) := by
  apply b.2.2.2 (rs[j],j)
  exact List.mem_iff_getElem?.mpr ⟨j,by
    rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_zipIdx,Nat.zero_add]⟩

-- Hardware obligations for the measured slice. Control sites are the
-- retained poll, which can be shared by two tickets. Zero-initialization,
-- publication addresses, memory orders and scopes remain mapping inputs.
structure Sites (p : Program E A Nat) (e : Execution E Nat) (rs : List Record) where
  tail : A
  signal : Nat → E
  published : ∀ w, p.access w = .write → p.address w = tail →
    p.writeValue w = 0 ∨ ∃ k, w = signal k ∧ p.writeValue w = stop k ∧ p.release w
  ordered : ∀ i k, i < k → p.access (signal k) = .write → p.programOrder (signal i) (signal k)
  observe : Nat → E
  observed : ∀ j (hj : j < rs.length),
    p.access (observe j) = .read ∧ p.address (observe j) = tail ∧
    p.acquire (observe j) ∧ e.readValue (observe j) = rs[j].tail
  compatible : ∀ k j, j < rs.length → p.scopeCompatible (signal k) (observe j)
  head : A
  ack : Nat → E
  refunds : ∀ w, p.access w = .write → p.address w = head →
    p.writeValue w = 0 ∨ ∃ h, w = ack h ∧ p.writeValue w = h ∧ refund rs.length h
  mid : ∀ h, refund rs.length h → h < rs.length → p.release (ack h)
  submit : ∀ j h, j < h → refund rs.length h → p.programOrder (observe j) (ack h)
  poll : Nat → E
  sampled : ∀ j, 4 ≤ j → ∀ hj : j < rs.length,
    p.access (poll j) = .read ∧ p.address (poll j) = head ∧
    p.acquire (poll j) ∧ e.readValue (poll j) = rs[j].head ∧ p.programOrder (poll j) (signal (j/2))
  scopes : ∀ h j, refund rs.length h → j < rs.length → p.scopeCompatible (ack h) (poll j)

def queue (b : batched js bs rs) (s : Sites p e rs) : Queue js.length p e where
  tail := s.tail
  signal := s.signal
  upto := stop
  batch j := j/2
  locate := by unfold stop; intros; omega
  published := s.published
  ordered := s.ordered
  observe := s.observe
  acquire := by
    intro j hj
    have h : j < rs.length := b.1 ▸ hj
    obtain ⟨rd,eq,acq,val⟩ := s.observed j h
    refine ⟨rd,eq,acq,?_⟩
    rw [val,(counters b j h).2,stop]
    omega
  compatible k j h := s.compatible k j (b.1 ▸ h)
  head := s.head
  ack := s.ack
  paid := refund rs.length
  refunds := by
    intro w wr eq
    rcases s.refunds w wr eq with zero | ⟨h,rf,val,paid⟩
    · exact .inl zero
    · exact .inr ⟨h,rf,val,paid,by rw [b.1]; exact paid.2.2⟩
  mid h paid lt := s.mid h paid (b.1 ▸ lt)
  submit j k lt paid _ := s.submit j k lt paid
  poll := s.poll
  initial j := 2*(j/2)
  admit := by
    intro j wrap hj
    have h : j < rs.length := b.1 ▸ hj
    obtain ⟨rd,eq,acq,val,po⟩ := s.sampled j wrap h
    refine ⟨rd,eq,acq,by omega,by omega,?_,po⟩
    rw [val,(counters b j h).1,creditAt]
    omega
  scopes h j paid lt := s.scopes h j paid (b.1 ▸ lt)

theorem tailSource (b : batched js bs rs) (s : Sites p e rs) (ok : Consistent p e)
    (j : Nat) (hj : j < rs.length) :
    e.readsFrom (s.observe j) = s.signal (j/2) ∧ p.release (s.signal (j/2)) ∧
    e.cause (s.signal (j/2)) (s.observe j) := by
  obtain ⟨rd,addr,_,val⟩ := s.observed j hj
  have vc := (ok.valueAgreement rd).symm.trans (val.trans (counters b j hj).2)
  rcases s.published _ (ok.rfIsWrite rd) ((ok.rfSameAddress rd).trans addr) with
    zero | ⟨k,rf,v,rel⟩
  · unfold stop at vc; omega
  have eq : k = j/2 := by unfold stop at v vc; omega
  rw [eq] at rf
  exact ⟨rf,rf ▸ rel,(queue b s).acquired ok j (by rw [b.1]; exact hj)⟩

theorem headSource (b : batched js bs rs) (s : Sites p e rs) (ok : Consistent p e)
    (j : Nat) (wrap : 4 ≤ j) (hj : j < rs.length) :
    e.readsFrom (s.poll j) = s.ack (creditAt j) ∧ p.release (s.ack (creditAt j)) ∧
    e.cause (s.ack (creditAt j)) (s.poll j) := by
  have value := (s.sampled j wrap hj).2.2.2.1.trans (counters b j hj).1
  obtain ⟨k,_,_,_,rf,v,rel,edge⟩ :=
    (queue b s).funded ok j wrap (by rw [b.1]; exact hj)
  have eq : creditAt j = k := value.symm.trans v
  rw [eq]
  exact ⟨rf,rel,edge⟩

#assert_proof_axioms tailSource
#assert_proof_axioms headSource
#assert_proof_axioms queue
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Trace
