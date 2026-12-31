import Reference
import Window

/-! Refinement of the batched implementation to the sealed interface.
A wait can retire several committed jobs, and a fence can be shared by
all later issues in one batch. A prefix may end before the last credit. -/
namespace N9.Batching
open CommVerify CommVerify.Completion CommVerify.EventGraph
open N9.ReceiverClosure N9.ReceiverLanes N9.Reference

structure Plan where
  policy : Policy
  flush : Bool
  batchFence : Bool
  early : Bool
  terminal : Bool
  deriving DecidableEq, Repr

structure Schedule where
  lo : Nat → Nat
  hi : Nat → Nat
  issuer : Nat
  job : Nat → GroupCopy
  committedAt : Nat → Nat
  sourceSafe : Nat → Nat
  recycle : Nat → Nat
  waitAt : Nat → Nat
  receiveFence : Nat → Crossing
  overwriteFence : Nat → Crossing

def Plan.cut (a : Plan) (m : Schedule) (q : Nat) :=
  if a.flush then m.hi q else q+1

def Plan.group (a : Plan) (m : Schedule) (q : Nat) : Store :=
  ⟨m.job q,m.issuer,.full,0,m.waitAt (a.cut m q)⟩

def Plan.enter (a : Plan) (m : Schedule) (d : Run) (q : Nat) :=
  m.receiveFence (if a.batchFence then (d.event q).batchFirst else q)

def Plan.admit (a : Plan) (m : Schedule) (q : Nat) :=
  m.overwriteFence (if a.batchFence then m.lo q else q)

/-- The wait and import rules are local contracts. There is no
assumption giving a causal edge from a payload write to a reader. -/
structure Send (a : Plan) (m : Schedule) (p : Graph) (x : Observation) (d : Run) (u : Ports) where
  ok : Consistent p x
  layout : Layout p d
  projects : u.projects x
  ctl : ∀ q, q < d.used → Control p x (d.event q)
  -- Shape of the observed nonempty batch, with a possible unwritten suffix.
  member : ∀ q, q < d.t.limit → m.lo q ≤ q ∧ q < m.hi q ∧ m.hi q ≤ m.lo q+2
  sameBatch : ∀ q, q < d.t.limit → ∀ j, m.lo q ≤ j → j < m.hi q → j < d.t.limit →
    m.lo j = m.lo q ∧ m.hi j = m.hi q
  committed : ∀ q, q < d.used →
    (m.job q).copy.ordinal = q ∧ (m.job q).copy.bytes = 576 ∧
    (m.job q).copy.destination = packed q 0 ∧ (m.job q).copy.owner = m.issuer ∧
    (m.job q).committed = true
  -- A source wait is sufficient to reuse shared storage only.
  retireSource : ∀ q, q < d.used → a.flush = true →
    u.before (m.committedAt q) (m.sourceSafe q) ∧
    u.before (m.sourceSafe q) (m.recycle q)
  reuseAfterFull : ∀ q, q < d.used → a.flush = false →
    u.before (m.waitAt (a.cut m q)) (m.recycle q)
  -- The last commit of each positive batch precedes the publishing full wait.
  last : ∀ q, q < d.used → u.before (m.committedAt (a.cut m q-1)) (m.waitAt (a.cut m q))
  commits : ∀ q, q < d.used → q+1 < a.cut m q →
    u.before (m.committedAt q) (m.committedAt (q+1))
  waitRule : ∀ q, q < d.used → (a.group m q).bound q →
    u.before (m.committedAt q) (m.waitAt (a.cut m q)) →
    ∃ v, (m.job q).effects = .written v
  exportAt : ∀ q, q < d.used → (a.group m q).covers q → ∀ b,
    u.before (u.node (d.put q b)) (a.group m q).exit
  -- A signalled count is an outer-loop boundary, never a partial batch.
  boundary : ∀ q, q < d.used → ∀ s, p.access s = .write →
    p.address s = p.address ((d.event q).poll 0) → q < p.writeValue s →
    m.hi q ≤ p.writeValue s ∧ ∃ start, start ≤ p.writeValue s ∧
      a.policy.signal start (p.writeValue s) = true
  release : ∀ q, q < d.used → ∀ s, p.access s = .write →
    p.address s = p.address ((d.event q).poll 0) →
    ∀ start, start ≤ p.writeValue s → a.policy.signal start (p.writeValue s) = true →
    a.cut m q ≤ p.writeValue s → p.release s ∧
      u.before (m.waitAt (a.cut m q)) (u.node s)
  fence : ∀ q, q < d.used → (a.enter m d q).valid 528
  toFence : ∀ q, q < d.used →
    u.before (u.node ((d.event q).poll 0)) (a.enter m d q).atPoint
  toIssue : ∀ q, q < d.used →
    u.before (a.enter m d q).atPoint (u.node (d.event q).issue)
  importAt : ∀ q, q < d.used → (a.enter m d q).valid 528 →
    u.before (a.enter m d q).atPoint (u.node (d.event q).issue) →
    ∀ b : Byte, b.val < 528 →
      u.before (u.node (d.event q).issue) (u.node ((d.event q).read 0 b))


variable {a : Plan} {m : Schedule} {p : Graph} {x : Observation} {d : Run} {u : Ports}

theorem within (f : Send a m p x d u) {q : Nat} (seen : q < d.used) :
    q < a.cut m q ∧ a.cut m q ≤ q+2 ∧ a.cut m q ≤ m.hi q := by
  obtain ⟨lo,hi,size⟩ := f.member q (Nat.lt_of_lt_of_le seen f.layout.length)
  unfold Plan.cut
  split <;> omega

theorem beforeFull (f : Send a m p x d u) {q : Nat} (seen : q < d.used) :
    u.before (m.committedAt q) (m.waitAt (a.cut m q)) := by
  have order := f.last q seen
  have range := within f seen
  by_cases one : a.cut m q = q+1
  · rw [show a.cut m q-1 = q by omega] at order
    exact order
  · rw [show a.cut m q-1 = q+1 by omega] at order
    exact u.trans (f.commits q seen (by omega)) order

theorem beforeRecycle (f : Send a m p x d u) {q : Nat} (seen : q < d.used) :
    u.before (m.committedAt q) (m.recycle q) := by
  cases mode : a.flush with
  | true =>
    have pair := f.retireSource q seen mode
    exact u.trans pair.1 pair.2
  | false => exact u.trans (beforeFull f seen) (f.reuseAfterFull q seen mode)

theorem sharedWait (f : Send a m p x d u) (flush : a.flush = true)
    {q j : Nat} (issued : q < d.t.limit) (same : m.lo q ≤ j)
    (inside : j < m.hi q) (also : j < d.t.limit) :
    (a.group m q).exit = (a.group m j).exit := by
  have endEq := (f.sameBatch q issued j same inside also).2
  simp [Plan.group,Plan.cut,flush,endEq]

def Send.forward (f : Send a m p x d u) : Forward p x d u where
  ok := f.ok
  layout := f.layout
  projects := f.projects
  ctl := f.ctl
  store := a.group m
  bound := by
    intro q seen
    obtain ⟨idx,len,dst,owner,commit⟩ := f.committed q seen
    exact ⟨idx,len,dst,rfl,rfl,owner,commit⟩
  waitRule := fun q h bound => f.waitRule q h bound (beforeFull f h)
  exportAt := f.exportAt
  signals := by
    intro q used s write loc large
    obtain ⟨endLe,start,le,pub⟩ := f.boundary q used s write loc large
    exact f.release q used s write loc start le pub (Nat.le_trans (within f used).2.2 endLe)
  enter := a.enter m d
  fence := f.fence
  toFence := f.toFence
  toIssue := f.toIssue
  importAt := f.importAt

/-- At the final iteration the CUDA loop's remaining count includes
that iteration until the decrement. Post-loop it no longer does. -/
def returnTest (a : Plan) (prev n remaining : Nat) : Bool :=
  decide (n-prev ≥ a.policy.threshold ∨ remaining = (if a.early then 1 else 0))

theorem guard {prev n : Nat} (le : n ≤ a.policy.total) :
    returnTest a prev n (a.policy.total-n + if a.early then 1 else 0) =
      a.policy.notify prev n := by
  simp only [returnTest, Policy.notify, decide_eq_decide]
  omega

/-- Prefiltering is allowed only if a hint can keep the old cache or
trigger the real acquire. It cannot itself install the cached head. -/
def refresh (base old hint acq : Nat) : Nat :=
  if base+2 ≤ 4+hint then acq else old

theorem filtered {base old hint acq : Nat} (needed : 4+old < base+2)
    (ok : base+2 ≤ 4+refresh base old hint acq) :
    refresh base old hint acq = acq ∧ base+2 ≤ 4+acq := by
  unfold refresh at *
  split <;> split at ok <;> omega

structure Receive (a : Plan) (m : Schedule) (p : Graph) (x : Observation) (d : Run) (u : Ports) where
  pre : Nat → Nat
  lead : ∀ q, q < d.used → u.before (u.node ((d.event q).poll 0)) (pre q)
  rendezvous : ∀ q, q < d.used → ∀ l (b : Byte), 528 ≤ b.val → b.val < 536 →
    u.before (pre q) (u.node ((d.event q).read l b))
  endWarp : Nat → Nat
  ordinary : ∀ q, q < d.used → ∀ l (b : Byte), Accessed l b → 528 ≤ b.val →
    u.before (u.node ((d.event q).read l b)) (endWarp q)
  tx : Nat → Nat
  waitAt : Nat → Nat
  phase : Nat → Nat
  capture : ∀ q, q < d.used → ∀ b : Byte, b.val < 528 →
    u.before (u.node ((d.event q).read 0 b)) (tx q)
  success : ∀ q, q < d.used →
    phase q ≤ q ∧ q ≤ phase q + 1 ∧ phase q % 2 = q % 2 ∧
    u.before (tx (phase q)) (waitAt q) ∧ u.before (waitAt q) (endWarp q)
  loop : ∀ q, q+1 < d.used → u.before (endWarp q) (endWarp (q+1))
  head : Graph
  sample : Observation
  legal : Consistent head sample
  sameTail : ∀ i j, i < d.used → j < d.used →
    p.address ((d.event i).poll 0) = p.address ((d.event j).poll 0)
  selected : Nat → Option Nat
  room : ∀ j, j < d.t.limit → m.lo j + 2 ≤ 4 +
    ((selected (m.lo j)).map sample.readValue).getD 0
  ret : Nat → Nat
  got : Nat → Nat
  leave : Nat → Crossing
  -- Identify the actual positive return, the receiver cut and loop
  -- counters, without assuming a synchronization edge across peers.
  observed : ∀ j, j < d.t.limit → ∀ r, selected (m.lo j) = some r →
    0 < sample.readValue r →
    head.access r = .read ∧ head.acquire r ∧ head.scopeCompatible (sample.readsFrom r) r ∧
    ∃ s : Ring, Reachable (Step a.policy) empty s ∧
      s.done < head.writeValue (sample.readsFrom r) ∧
      head.writeValue (sample.readsFrom r) ≤ s.tail ∧
      head.writeValue (sample.readsFrom r) ≤ d.used ∧
      returnTest a s.head (head.writeValue (sample.readsFrom r))
        (a.policy.total-head.writeValue (sample.readsFrom r) + if a.early then 1 else 0) = true
  -- The release site is after all source-slot readers of the last
  -- ticket, even if independent output stores have not yet run.
  release : ∀ j, j < d.t.limit → ∀ r, selected (m.lo j) = some r →
    0 < sample.readValue r → ∀ s : Ring, Reachable (Step a.policy) empty s →
    Step a.policy s (pull a.policy s (head.writeValue (sample.readsFrom r))) →
    (pull a.policy s (head.writeValue (sample.readsFrom r))).credits = s.credits+1 →
    (a.terminal = false ∨ head.writeValue (sample.readsFrom r) < a.policy.total) →
    head.release (sample.readsFrom r) ∧ (leave (sample.readsFrom r)).valid 528 ∧
    u.before (endWarp (head.writeValue (sample.readsFrom r)-1))
      (leave (sample.readsFrom r)).atPoint ∧
    u.before (leave (sample.readsFrom r)).atPoint (ret (sample.readsFrom r))
  liftSync : ∀ a, head.access a = .read → sample.cause (sample.readsFrom a) a →
    (leave (sample.readsFrom a)).valid 528 → u.before (ret (sample.readsFrom a)) (got a)
  enter : ∀ j, j < d.t.limit → ∀ r, selected (m.lo j) = some r →
    (a.admit m j).valid 576 ∧ u.before (got r) (a.admit m j).atPoint
  overwrite : ∀ j, j < d.t.limit → (a.admit m j).valid 576 → ∀ b : RecordByte,
    u.before (a.admit m j).atPoint (u.node (d.put j b))


/-- Local program order and the tail synchronization embed into the
same cut order as the two projections. No head RF edge is imported
here. In particular there is no assumption about the value polled. -/
structure Chain (a : Plan) (m : Schedule) (p : Graph) (x : Observation)
    (d : Run) (u : Ports) (h : Receive a m p x d u) : Prop where
  count : d.t.limit ≤ a.policy.total
  branch : ∀ j, j < d.t.limit → ∀ r, h.selected (m.lo j) = some r →
    u.before (h.got r) (m.committedAt j)
  tailSync : ∀ r, p.access r = .read → p.acquire r →
    p.release (x.readsFrom r) → p.scopeCompatible (x.readsFrom r) r →
    u.before (u.node (x.readsFrom r)) (u.node r)
  -- This is intra-consumer order, even for a relaxed terminal store.
  localReturn : ∀ j, j < d.t.limit → ∀ r, h.selected (m.lo j) = some r →
    0 < h.sample.readValue r →
    u.before (h.endWarp (h.head.writeValue (h.sample.readsFrom r)-1))
      (h.ret (h.sample.readsFrom r))
  project : ∀ r w, h.head.access r = .read → h.head.access w = .write →
    u.before (h.got r) (h.ret w) → h.sample.cause r w

/-- A positive head cannot finance an actual payload write strictly
inside the prefix it acknowledges. Using it would form a cycle through
a required tail release and the successful acquire. A final empty scan
has no such write and is intentionally outside this theorem. -/
theorem noSelfFinance (f : Send a m p x d u) (h : Receive a m p x d u)
    (c : Chain a m p x d u h) {j r : Nat} (live : j < d.t.limit)
    (sel : h.selected (m.lo j) = some r) (pos : 0 < h.sample.readValue r) :
    h.head.writeValue (h.sample.readsFrom r) ≤ j := by
  obtain ⟨rd,_,_,_,_,_,_,seen,_⟩ := h.observed j live r sel pos
  apply Nat.le_of_not_gt
  intro inside
  let n := h.head.writeValue (h.sample.readsFrom r)
  have prior : j < n := inside
  have used : n ≤ d.used := seen
  have last : n-1 < d.used := by omega
  have cmd := c.branch j live r sel
  have ctl := f.ctl (n-1) last
  have poll := ctl.pollRead 0
  have gt := ctl.guard
  rw [f.layout.index _ last,f.ok.valueAgreement poll] at gt
  have covers : j < p.writeValue (x.readsFrom ((d.event (n-1)).poll 0)) := by omega
  -- Use the last consumed ticket's guard. Tail polls on a queue
  -- name a common word even across batches.
  have jSeen : j < d.used := by omega
  have addr := (f.ok.rfSameAddress poll).trans (h.sameTail _ _ last jSeen)
  obtain ⟨rel,sig⟩ := f.forward.signals j jSeen _ (f.ok.rfIsWrite poll) addr covers
  have sync := c.tailSync _ poll (ctl.acquire 0) rel (ctl.scope 0)
  have pre := h.lead (n-1) last
  have loadMeta := h.rendezvous (n-1) last 0 528 (by decide) (by decide)
  have joined := h.ordinary (n-1) last 0 528 (.inr (.inl ⟨by decide,by decide⟩)) (by decide)
  have early := u.trans cmd (u.trans (beforeFull f jSeen) sig)
  have late := u.trans sync (u.trans pre (u.trans loadMeta (u.trans joined
    (c.localReturn j live r sel pos))))
  have cycle := c.project r _ rd (h.legal.rfIsWrite rd) (u.trans early late)
  exact h.legal.noFutureSource rd cycle rfl

theorem terminalUnused (f : Send a m p x d u) (h : Receive a m p x d u)
    (c : Chain a m p x d u h) {j r : Nat} (live : j < d.t.limit)
    (sel : h.selected (m.lo j) = some r) (pos : 0 < h.sample.readValue r) :
    h.head.writeValue (h.sample.readsFrom r) < a.policy.total :=
  Nat.lt_of_le_of_lt (noSelfFinance f h c live sel pos) (Nat.lt_of_lt_of_le live c.count)

def Receive.reverse (h : Receive a m p x d u) (f : Send a m p x d u)
    (c : a.terminal = true → Chain a m p x d u h) (valid : a.policy.valid) : Reverse p x d u where
  pre := h.pre
  lead := h.lead
  rendezvous := h.rendezvous
  endWarp := h.endWarp
  ordinary := h.ordinary
  tx := h.tx
  waitAt := h.waitAt
  phase := h.phase
  capture := h.capture
  success := h.success
  loop := h.loop
  head := h.head
  sample := h.sample
  legal := h.legal
  selected := h.selected
  room := h.room
  ret := h.ret
  got := h.got
  leave := h.leave
  liftSync := h.liftSync
  enter := h.enter
  overwrite := h.overwrite
  base := m.lo
  member := by
    intro j live
    obtain ⟨lo,hi,bound⟩ := f.member j live
    exact ⟨lo,by omega⟩
  admit := a.admit m
  origin := by
    intro j live r selected pos
    obtain ⟨rd,acq,sc,s,reach,adv,le,seen,take⟩ := h.observed j live r selected pos
    have upto := Nat.le_trans le (reachable valid reach).sent
    rw [guard upto] at take
    have count : (pull a.policy s (h.head.writeValue (h.sample.readsFrom r))).credits =
        s.credits+1 := by simp [pull,take]
    obtain ⟨rel,exit,last,off⟩ := h.release j live r selected pos s reach (.receive adv le) count
      (by
        cases term : a.terminal with
        | false => exact .inl rfl
        | true => exact .inr (terminalUnused f h (c term) live selected pos))
    exact ⟨rd,acq,sc,rel,seen,exit,last,off⟩

/-- Reuse the sealed theorem and its exclusion of both old and future
sources. No old broadcast, scoreboard or physical-clock contract. -/
theorem transfer (f : Send a m p x d u) (h : Receive a m p x d u)
    (c : a.terminal = true → Chain a m p x d u h) (valid : a.policy.valid) :
    (∀ j, j < d.used → Correct x d j) ∧
    (∀ i j, j < d.t.limit → i+4 ≤ j → ∀ b : RecordByte, x.cause (d.put i b) (d.put j b)) ∧
    (∀ i j, j < d.t.limit → i+4 ≤ j → ∀ l b, Accessed l b →
      x.cause ((d.event i).read l b) (d.put j (widen b))) := by
  let back := h.reverse f c valid
  exact ⟨strengthened f.forward back,
    fun _ _ hj gap b => writeOrder f.forward back hj gap b,
    fun _ _ hj gap l b used => reuse f.forward back hj gap l b used⟩

#assert_proof_axioms beforeFull
#assert_proof_axioms beforeRecycle
#assert_proof_axioms sharedWait
#assert_proof_axioms guard
#assert_proof_axioms filtered
#assert_proof_axioms noSelfFinance
#assert_proof_axioms terminalUnused
#assert_proof_axioms transfer
end N9.Batching
