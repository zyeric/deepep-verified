import DispatchIndex

namespace N9.Handoff
open JointReceiver JointSender.Composition
open N9.ReceiverClosure N9.Reference N9.Batching N9.ReceiverLanes

-- Original and strengthened kernels have different hardware premises.
-- Neither case takes byte correctness or the final output as a premise.
inductive Path (p : Graph) (x : Observation) (d : Run) : Prop where
  | original (h : Realized p x d)
      (coverage : ∀ q, q < d.used → AllCovered x (d.event q))
      (fresh : ∀ q, q < d.used → ∀ b : ReceiverLanes.Byte, b.val < 528 →
        (d.lookup q b).reuse = false)
  | reference {a : Plan} {m : Schedule} {u : Ports}
      (f : Send a m p x d u) (h : Receive a m p x d u)
      (c : a.terminal = true → Chain a m p x d u h) (valid : a.policy.valid)

theorem Path.reads {p : Graph} {x : Observation} {d : Run} (path : Path p x d) :
    ∀ q, q < d.used → Correct x d q := by
  cases path with
  | original h coverage fresh => exact original_under_conditions h coverage fresh
  | reference f h c valid => exact (transfer f h c valid).1

-- The allocation and program are per queue. On a GPU the correspondence
-- must also include absence of extraneous writers (Layout.owners).
structure Queue (src : Source) (history : List Image) where
  p : Graph
  x : Observation
  d : Run
  path : Path p x d
  issued : d.t.limit ≤ history.length
  bind : Supplied src d (history.take d.used)

namespace Queue
variable {src : Source} {history : List Image}

def stores (a : Queue src history) (dst : Fin 2) (r : Fin 8) :=
  writes (rankOf dst r) a.x a.d (book (wanted dst r) a.x a.d (history.take a.d.used))

theorem used (a : Queue src history) : a.d.used ≤ history.length := by
  apply Nat.le_trans _ a.issued
  cases a.path with
  | original h _ _ => exact h.layout.length
  | reference f _ _ _ => exact f.layout.length

theorem partialRows (a : Queue src history) {dst : Fin 2} {r : Fin 8}
    (pref : SourcesPrefix history (wanted dst r)) :
    (a.stores dst r).length = a.d.used ∧
    CorrectRows src (rankOf dst r) (wanted dst r) (a.stores dst r) :=
  placeValues _ a.path.reads a.bind (List.length_take_of_le a.used)
    (sourcesPrefix_pre (List.take_prefix _ _) pref)

-- The external user sees the last writer per output coordinate after
-- kernel join. The premise only relates actual stores to the host
-- snapshot. It does not supply their row addresses, count or content.
def Observed (out : Nat → Option Row) (ops : List (Nat × Row)) : Prop :=
  ∀ pos, out pos = ops.reverse.lookup pos

theorem readback {out : Nat → Option Row} {ops : List (Nat × Row)}
    (seen : Observed out ops) (unique : (ops.map Prod.fst).Nodup) (pos : Nat) (row : Row) :
    out pos = some row ↔ (pos,row) ∈ ops := by
  rw [seen]
  clear seen
  induction ops with
  | nil => simp
  | cons pair xs ih =>
    obtain ⟨k,v⟩ := pair
    obtain ⟨away,tail⟩ := List.nodup_cons.mp unique
    rw [List.reverse_cons,List.lookup_append]
    by_cases eq : pos = k
    · subst k
      have missed : xs.reverse.lookup pos = none := by
        rw [List.lookup_eq_none_iff]
        intro a mem
        simp only [bne_iff_ne]
        intro bad
        exact away (List.mem_map.mpr ⟨a,List.mem_reverse.mp mem,bad.symm⟩)
      have absent : (pos,row) ∉ xs := fun h => away (List.mem_map.mpr ⟨_,h,rfl⟩)
      simp [missed,absent,eq_comm]
    · have skip : List.lookup pos [(k,v)] = none := by simp [List.lookup_cons,show (pos == k) = false by simpa using eq]
      rw [skip]
      cases found : xs.reverse.lookup pos <;> simp [eq,← ih tail,found]

def Result (src : Source) (dst : Fin 2) (r : Fin 8) (out : Nat → Option Row) : Prop :=
  (∀ pos, out pos =
    ((orderedOutput (wanted dst r))[pos]?).map (expected src (rankOf dst r))) ∧
  (∀ s t pos, lookup dst r s t = some pos ↔
    ∃ img, (orderedOutput (wanted dst r))[pos]? = some img ∧
    img.source = s ∧ img.token = t.val ∧
    img.mask = Fixture.tokenMask s dst t.val ∧ img.mask.testBit r.val = true ∧
    out pos = some (expected src (rankOf dst r) img))

theorem handoff (a : Queue src history) {dst : Fin 2} {r : Fin 8}
    (pref : SourcesPrefix history (wanted dst r))
    (full : history.length = (orderedOutput (wanted dst r)).length)
    (done : a.d.used = history.length)
    {out : Nat → Option Row} (obs : Observed out (a.stores dst r)) :
    ((a.stores dst r).map Prod.fst).Nodup ∧ Result src dst r out := by
  obtain ⟨len,unique,sound,cover⟩ := a.partialRows pref
  have all := cover (len.trans (done.trans full))
  have byPos (pos) : out pos =
      ((orderedOutput (wanted dst r))[pos]?).map (expected src (rankOf dst r)) := by
    cases found : (orderedOutput (wanted dst r))[pos]? with
    | none =>
      cases seen : out pos with
      | none => rfl
      | some row =>
        obtain ⟨_,bad,_⟩ := sound _ _ ((readback obs unique _ _).mp seen)
        rw [found] at bad
        contradiction
    | some img => exact (readback obs unique _ _).mpr (all _ _ found)
  refine ⟨unique,byPos,?_⟩
  intro s t pos
  rw [lookup_iff]
  constructor
  · rintro ⟨img,loc,tag,token⟩
    obtain ⟨_,mask,bit⟩ := validImage loc
    rw [tag,token] at mask
    exact ⟨img,loc,tag,token,mask,bit,by rw [byPos,loc]; rfl⟩
  · rintro ⟨img,loc,tag,token,_⟩
    exact ⟨img,loc,tag,token⟩
end Queue

-- A common reachable state supplies all producer streams. Retirement
-- establishes the number of selected tickets, not their completion.
theorem normalDispatch {s : State} (reach : Reached s) (src : Source)
    (queues : ∀ dst r, Queue src (selected s dst r))
    (retired : ∀ dst r, (s.delivery.joint.lanes dst r).forwarder.retired = true)
    (consumed : ∀ dst r, (queues dst r).d.used = (selected s dst r).length)
    (out : Fin 2 → Fin 8 → Nat → Option Row)
    (observe : ∀ dst r, Queue.Observed (out dst r) ((queues dst r).stores dst r)) :
    ∀ dst r, (((queues dst r).stores dst r).map Prod.fst).Nodup ∧
      Queue.Result src dst r (out dst r) :=
  fun dst r => (queues dst r).handoff (ordered reach dst r)
    (drained reach (retired dst r)) (consumed dst r) (observe dst r)

#assert_proof_axioms Path.reads
#assert_proof_axioms Queue.partialRows
#assert_proof_axioms Queue.handoff
#assert_proof_axioms normalDispatch
end N9.Handoff
