import ReceiverClosure

/-! A projection for the normal four-slot transfer. Extra sync points are
hidden by contraction. They are neither cycle counts nor data RF events.
Only local edges, typed handoffs and proxy-valid endpoints may be projected. -/
namespace N9.Reference
open CommVerify.EventGraph CommVerify.Completion
open N9.ReceiverLanes N9.ReceiverClosure N9.ReceiverCreditV2

structure Ports where
  node : Nat → Nat
  before : Nat → Nat → Prop
  trans : ∀ {i j k}, before i j → before j k → before i k
  strict : ∀ i, ¬ before i i

def Ports.projects (u : Ports) (x : Observation) : Prop :=
  ∀ {i j}, u.before (u.node i) (u.node j) → x.cause i j

/-- The scope is one issuer and one ticket. The implicit completion
conversion is usable only for the covered committed store. -/
structure Store where
  job : GroupCopy
  waiter : Nat
  mode : WaitMode
  pendingGroups : Nat
  exit : Nat

def Store.bound (s : Store) (q : Nat) : Prop :=
  s.job.copy.ordinal = q ∧ s.job.copy.bytes = 576 ∧
  s.job.copy.destination = packed q 0 ∧ s.pendingGroups = 0 ∧
  s.mode = .full ∧ s.job.copy.owner = s.waiter ∧ s.job.committed = true

def Store.covers (s : Store) (q : Nat) : Prop :=
  s.job.copy.ordinal = q ∧ s.job.copy.bytes = 576 ∧
  s.job.copy.destination = packed q 0 ∧ s.pendingGroups = 0 ∧
  s.mode = .full ∧ s.job.covers s.waiter s.mode = true

instance (s : Store) (q : Nat) : Decidable (s.covers q) := by
  unfold Store.covers
  infer_instance

structure Crossing where
  atPoint : Nat
  global : Bool
  issuer : Nat
  byThread : Nat
  bytes : Nat

def Crossing.valid (f : Crossing) (n : Nat) : Prop :=
  f.global = true ∧ f.issuer = f.byThread ∧ f.bytes = n

instance (f : Crossing) (n : Nat) : Decidable (f.valid n) := by
  unfold Crossing.valid
  infer_instance

/-- The two edit variant. No physical delivery cut, validation time,
system scoreboard, live-request lifetime, or single-tail broadcast. -/
structure Forward (p : Graph) (x : Observation) (d : Run) (u : Ports) where
  ok : Consistent p x
  layout : Layout p d
  projects : u.projects x
  ctl : ∀ q, q < d.used → Control p x (d.event q)
  store : Nat → Store
  bound : ∀ q, q < d.used → (store q).bound q
  -- Semantic rule for a successful full wait on this committed group.
  waitRule : ∀ q, q < d.used → (store q).bound q →
    ∃ v, (store q).job.effects = .written v
  exportAt : ∀ q, q < d.used → (store q).covers q → ∀ b,
    u.before (u.node (d.put q b)) (store q).exit
  signals : ∀ q, q < d.used → ∀ s, p.access s = .write →
    p.address s = p.address ((d.event q).poll 0) → q < p.writeValue s →
    p.release s ∧ u.before (store q).exit (u.node s)
  enter : Nat → Crossing
  fence : ∀ q, q < d.used → (enter q).valid 528
  toFence : ∀ q, q < d.used →
    u.before (u.node ((d.event q).poll 0)) (enter q).atPoint
  toIssue : ∀ q, q < d.used →
    u.before (enter q).atPoint (u.node (d.event q).issue)
  importAt : ∀ q, q < d.used → (enter q).valid 528 →
    u.before (enter q).atPoint (u.node (d.event q).issue) →
    ∀ b : Byte, b.val < 528 →
      u.before (u.node (d.event q).issue) (u.node ((d.event q).read 0 b))

variable {p : Graph} {x : Observation} {d : Run} {u : Ports} {q : Nat}

theorem Forward.full (f : Forward p x d u) (j : Nat) (used : j < d.used) :
    (f.store j).covers j := by
  obtain ⟨ordinal,size,dst,zero,mode,owner,commit⟩ := f.bound j used
  obtain ⟨v,done⟩ := f.waitRule j used (f.bound j used)
  exact ⟨ordinal,size,dst,zero,mode,by simp [GroupCopy.covers,owner,commit,mode,done,BulkEffect.done]⟩

theorem mapping (f : Forward p x d u) (used : q < d.used) :
    Mapping p x (d.event q) := by
  refine ⟨f.ctl q used,?_,?_⟩
  · intro s w a large
    rw [f.layout.index q used] at large
    obtain ⟨release,ord⟩ := f.signals q used s w a large
    refine ⟨release,?_⟩
    intro b
    rw [f.layout.identity q used b]
    exact f.projects (u.trans (f.exportAt q used (f.full q used) (widen b)) ord)
  · intro b lo
    exact f.projects (f.importAt q used (f.fence q used) (f.toIssue q used) b lo)

/-- Carry the particular successful acquire into the async path through
the matching global fence, independently of other lanes' RF sources. -/
theorem inbound (f : Forward p x d u) (used : q < d.used)
    (b : Byte) (lo : b.val < 528) :
    x.cause ((d.event q).write b) ((d.event q).read 0 b) := by
  have m := mapping f used
  exact f.ok.causeTrans (acquired f.ok m.toControl m.published 0 m.guard b)
    (f.projects (u.trans (f.toFence q used) (u.trans (f.toIssue q used)
      (f.importAt q used (f.fence q used) (f.toIssue q used) b lo))))

def RoutedAll (x : Observation) (d : Run) :=
  ∀ j, j < d.used → Routed x (d.event j)

theorem ahead (f : Forward p x d u) (routes : RoutedAll x d)
    (used : q < d.used) (l : Lane) (b : Byte) (a : Accessed l b) :
    x.cause ((d.event q).write b) ((d.event q).read l b) := by
  by_cases lo : b.val < 528
  · have leader : l = 0 := by
      rcases a with h|h|h
      · exact h.2
      all_goals omega
    subst l
    exact inbound f used b lo
  · exact orderedGenericRouted f.ok (f.ctl q used) (mapping f used).published
      (routes q used) l b a (by omega)

def Past (x : Observation) (d : Run) :=
  ∀ i j, i + 4 ≤ j → j < d.used → ∀ b : Byte,
    packed i (widen b) = packed j (widen b) →
    x.coherence (d.put i (widen b)) (d.put j (widen b))

def Excluded (x : Observation) (d : Run) :=
  ∀ i j, i < d.used → j < d.t.limit → i + 4 ≤ j → ∀ l b, Accessed l b →
    x.readsFrom ((d.event i).read l b) ≠ d.put j (widen b)

/-- Common proof for both variants, also for a prefix containing
issued but unconsumed tickets. Excluded rules out future RF, discharged
by pair or strengthened. No intended RF or payload value is supplied. -/
theorem current (f : Forward p x d u) (routes : RoutedAll x d)
    (past : Past x d) (excluded : Excluded x d) (used : q < d.used) :
    Correct x d q := by
  intro l b a
  have live := Nat.lt_of_lt_of_le used f.layout.length
  have rd := (f.ctl q used).data l b a
  have order := ahead f routes used l b a
  rw [f.layout.identity q used b] at order
  obtain ⟨w,nonInit,addr,val,small⟩ := f.layout.writer q live (widen b)
  obtain ⟨rf,source⟩ := CommVerify.ProxySnapshot.current f.ok rd
    (f.ok.noOlderSource rd order) (by
      intro z wr alias
      rw [f.layout.reader q used l b a] at alias
      have bound : (p.address z).2 < 2304 := by rw [alias]; simp [packed,widen]; omega
      rcases f.layout.owners z wr (by rw [alias]) bound with init|⟨j,jlim,k,rfl⟩
      · exact .inr (.inl (f.ok.initializationCoherent wr w (alias.trans addr.symm) init nonInit))
      have line := (f.layout.writer j jlim k).2.2.1.symm.trans alias
      have eq := congrArg Prod.snd line
      obtain ⟨sameByte,split⟩ := collide eq
      subst k
      rcases split with rfl|old|future
      · exact .inl rfl
      · exact .inr (.inl (past j q old used b eq))
      · exact .inr (.inr (excluded q j used jlim future l b a)))
  exact ⟨rf,source.trans val,by rw [source,val]; exact small⟩

theorem pair (f : Forward p x d u) (routes : RoutedAll x d) (past : Past x d)
    (credit : Realization d.t)
    (response : ∀ i j, i < d.used → j < d.t.limit → ∀ l b, Accessed l b →
      x.readsFrom ((d.event i).read l b) = d.put j (widen b) →
        d.t.issue j ≤ d.t.done i (actor l b)) :
    ∀ i, i < d.used → Correct x d i := by
  intro i used
  apply current f routes past _ used
  intro q j seen issued wrap l b a rf
  exact no_future credit issued wrap _ (response q j seen issued l b a rf)

/-- A separate control-word projection for the return channel.
Its event identifiers are local to this projection. They do not share
the payload address space. A cached poll may be reused. -/
structure Reverse (p : Graph) (x : Observation) (d : Run) (u : Ports) where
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
  base : Nat → Nat
  selected : Nat → Option Nat
  member : ∀ j, j < d.t.limit → base j ≤ j ∧ j < base j + 2
  room : ∀ j, j < d.t.limit → base j + 2 ≤ 4 +
    ((selected (base j)).map sample.readValue).getD 0
  ret : Nat → Nat
  got : Nat → Nat
  leave : Nat → Crossing
  admit : Nat → Crossing
  -- Every *positive* word observed on a selected head poll comes
  -- from a release at an actual batch end, not the initial zero.
  origin : ∀ j, j < d.t.limit → ∀ a, selected (base j) = some a →
    0 < sample.readValue a →
    head.access a = .read ∧ head.acquire a ∧ head.scopeCompatible (sample.readsFrom a) a ∧
    head.release (sample.readsFrom a) ∧ head.writeValue (sample.readsFrom a) ≤ d.used ∧
    (leave (sample.readsFrom a)).valid 528 ∧
    u.before (endWarp (head.writeValue (sample.readsFrom a)-1))
      (leave (sample.readsFrom a)).atPoint ∧
    u.before (leave (sample.readsFrom a)).atPoint (ret (sample.readsFrom a))
  liftSync : ∀ a, head.access a = .read → sample.cause (sample.readsFrom a) a →
    (leave (sample.readsFrom a)).valid 528 → u.before (ret (sample.readsFrom a)) (got a)
  enter : ∀ j, j < d.t.limit → ∀ a, selected (base j) = some a →
    (admit j).valid 576 ∧ u.before (got a) (admit j).atPoint
  overwrite : ∀ j, j < d.t.limit → (admit j).valid 576 → ∀ b : RecordByte,
    u.before (admit j).atPoint (u.node (d.put j b))

theorem joined (f : Forward p x d u) (h : Reverse p x d u) : RoutedAll x d := by
  intro i seen
  intro _ l b lo hi
  exact ⟨0,(f.ctl i seen).guard,f.projects (u.trans (h.lead i seen)
    (h.rendezvous i seen l b lo hi))⟩

theorem finished (h : Reverse p x d u) (seen : q < d.used)
    (l : Lane) (b : Byte) (a : Accessed l b) :
    u.before (u.node ((d.event q).read l b)) (h.endWarp q) := by
  by_cases ge : 528 ≤ b.val
  · exact h.ordinary q seen l b a ge
  have zero : l = 0 := by
    rcases a with z|z|z
    · exact z.2
    all_goals omega
  subst l
  obtain ⟨down,up,same,tx,w⟩ := h.success q seen
  rw [show h.phase q = q by omega] at tx
  exact u.trans (h.capture q seen b (by omega)) (u.trans tx w)

theorem through (h : Reverse p x d u) {k : Nat} (used : k < d.used) (le : q ≤ k)
    (l : Lane) (b : Byte) (a : Accessed l b) :
    u.before (u.node ((d.event q).read l b)) (h.endWarp k) := by
  induction k with
  | zero =>
    have eq : q = 0 := by omega
    subst q
    exact finished h used l b a
  | succ k ih =>
    by_cases same : q = k+1
    · subst q; exact finished h used l b a
    exact u.trans (ih (by omega) (by omega)) (h.loop k used)

/-- The room check forces a real, covering return even when the producer
reuses a cached poll or the consumer skips several head values. -/
theorem admission (h : Reverse p x d u) {j : Nat} (issued : j < d.t.limit)
    (wrap : q + 4 ≤ j) :
    ∃ a, h.selected (h.base j) = some a ∧ q < h.sample.readValue a := by
  have pos := h.member j issued
  have cap := h.room j issued
  cases sel : h.selected (h.base j) with
  | none => simp [sel] at cap; omega
  | some a => simp [sel] at cap; exact ⟨a,rfl,by omega⟩

theorem afterRead (f : Forward p x d u) (h : Reverse p x d u)
    {j : Nat} (issued : j < d.t.limit) (wrap : q + 4 ≤ j)
    (l : Lane) (b : Byte) (a : Accessed l b) (dst : RecordByte) :
    q < d.used ∧ x.cause ((d.event q).read l b) (d.put j dst) := by
  obtain ⟨r,sel,covers⟩ := admission h issued wrap
  obtain ⟨rd,acq,sc,rel,used,global,prior,ret⟩ := h.origin j issued r sel (by omega)
  rw [h.legal.valueAgreement rd] at covers
  have arrival := through h (k:=h.head.writeValue (h.sample.readsFrom r)-1)
    (q:=q) (by omega) (by omega) l b a
  have sync := h.liftSync r rd (h.legal.directSyncCausal rd rel acq sc) global
  obtain ⟨valid,got⟩ := h.enter j issued r sel
  refine ⟨by omega,?_⟩
  exact f.projects (u.trans arrival (u.trans prior (u.trans ret (u.trans sync
    (u.trans got (h.overwrite j issued valid dst))))))

theorem reuse (f : Forward p x d u) (h : Reverse p x d u)
    {j : Nat} (issued : j < d.t.limit) (wrap : q + 4 ≤ j)
    (l : Lane) (b : Byte) (a : Accessed l b) :
    x.cause ((d.event q).read l b) (d.put j (widen b)) :=
  (afterRead f h issued wrap l b a (widen b)).2

/-- The last eight bytes have no payload reader. Order even those writes
via the same covering signal, a genuine metadata participant and head.
The new generation may be issued without having been consumed yet. -/
theorem writeOrder (f : Forward p x d u) (h : Reverse p x d u)
    {j : Nat} (issued : j < d.t.limit) (wrap : q + 4 ≤ j)
    (b : RecordByte) : x.cause (d.put q b) (d.put j b) := by
  obtain ⟨seen,after⟩ := afterRead f h issued wrap 0 528
    (.inr (.inl ⟨by decide,by decide⟩)) b
  have ctl := f.ctl q seen
  have rd := ctl.pollRead 0
  have gt := ctl.guard
  rw [f.layout.index q seen,f.ok.valueAgreement rd] at gt
  obtain ⟨rel,ord⟩ := f.signals q seen _ (f.ok.rfIsWrite rd) (f.ok.rfSameAddress rd) gt
  have release := f.projects (u.trans (f.exportAt q seen (f.full q seen) b) ord)
  have sync := f.ok.directSyncCausal rd rel (ctl.acquire 0) (ctl.scope 0)
  have metadata := f.ok.programOrderCausal (ctl.metadata 0 528 (by decide) (by decide))
  exact f.ok.causeTrans release (f.ok.causeTrans sync (f.ok.causeTrans metadata after))

theorem history (f : Forward p x d u) (h : Reverse p x d u) : Past x d := by
  intro i j wrap used b eq
  have live := Nat.lt_of_lt_of_le used f.layout.length
  obtain ⟨wi,_,ai,_⟩ := f.layout.writer i (by omega) (widen b)
  obtain ⟨wj,_,aj,_⟩ := f.layout.writer j live (widen b)
  exact f.ok.causalWritesCoherent wi wj (by rw [ai,aj,eq])
    (writeOrder f h live wrap (widen b))

theorem strengthened (f : Forward p x d u) (h : Reverse p x d u) :
    ∀ j, j < d.used → Correct x d j := by
  intro j used
  apply current f (joined f h) (history f h) _ used
  intro q k seen issued wrap l b a
  exact f.ok.noFutureSource ((f.ctl q seen).data l b a) (reuse f h issued wrap l b a)

#assert_proof_axioms Forward.full
#assert_proof_axioms mapping
#assert_proof_axioms inbound
#assert_proof_axioms ahead
#assert_proof_axioms current
#assert_proof_axioms pair
#assert_proof_axioms joined
#assert_proof_axioms through
#assert_proof_axioms admission
#assert_proof_axioms afterRead
#assert_proof_axioms reuse
#assert_proof_axioms writeOrder
#assert_proof_axioms history
#assert_proof_axioms strengthened
end N9.Reference
