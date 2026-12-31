import ProgressInput

/-! Sufficient guards for productive work. A guard can require several actual
attempts (including an old scan's finish). No history or liveness premise
occurs in the terminal predicate. -/
namespace Q1.Progress
open CommVerify N9.Batching

structure Link where
  ready : Nat
  sent : Nat
  published : Nat
  issued : Nat
  applied : Nat
  deriving DecidableEq, Repr

structure Port where
  report : S → Nat
  postedInputs : Nat
  retired : Bool
  tail : Nat
  done : Nat
  head : Nat

def Port.seen (p : Port) := p.report 0 + p.report 1

structure Cut where
  joined : S → Bool
  link : D → S → Link
  port : D → R → Port
  exited : D → Bool

structure Link.Bounds (x : Link) (n : Nat) : Prop where
  readyBound : x.ready ≤ n
  reserved : x.ready ≤ x.applied + 4
  submitted : x.sent ≤ x.ready
  visible : x.published ≤ x.sent
  landed : x.applied ≤ x.issued

structure Port.Bounds (a : Input) (d : D) (r : R) (x : Port) : Prop where
  window : ∃ w, Reachable (Step (a.policy d r)) empty w ∧
    x.tail = w.tail ∧ x.done = w.done ∧ x.head = w.head
  posted : x.postedInputs ≤ x.seen
  ended : x.retired = true → x.postedInputs = x.seen ∧ x.tail = a.rows d r ∧
    ∀ s, x.report s = a.total d s

structure Valid (a : Input) (q : Cut) : Prop where
  links : ∀ d s, (q.link d s).Bounds (a.total d s)
  owners : ∀ d r, (q.port d r).Bounds a d r
  issued : ∀ d r s, (q.link d s).issued ≤ (q.port d r).report s
  inspected : ∀ d r s, (q.port d r).report s ≤ (q.link d s).published
  packed : ∀ s, q.joined s = true → ∀ d, (q.link d s).ready = a.total d s
  stopped : ∀ d, q.exited d = true → ∀ r, (q.port d r).retired = true

inductive Work
  | pack (s : S)
  | send (d : D) (s : S)
  | deliver (d : D) (s : S)
  | forward (d : D) (r : R)
  | post (d : D) (r : R)
  | retire (d : D) (r : R)
  | consume (d : D) (r : R)
  | issue (d : D) (s : S)
  | apply (d : D) (s : S)
  | exit (d : D)

def Link.canSend (x : Link) (n : Nat) : Prop :=
  x.sent < x.ready ∧ (x.sent + 2 ≤ x.ready ∨ x.ready = n)

def Port.room (x : Port) := x.tail + 2 ≤ 4 + x.head

/-- A sufficient credit opportunity. Only unfinished columns are needed.
Their readers cannot have retired, and a fresh pass takes the whole delta. -/
def Ready (a : Input) (q : Cut) : Work → Prop
  | .pack s => q.joined s = false ∧
      ∀ d, (q.link d s).ready < a.total d s → (q.link d s).ready < (q.link d s).applied + 4
  | .send d s => (q.link d s).canSend (a.total d s)
  | .deliver d s => (q.link d s).published < (q.link d s).sent
  | .forward d r => (q.port d r).room ∧ ∃ s, (q.port d r).report s < (q.link d s).published
  | .post d r => (q.port d r).postedInputs < (q.port d r).seen
  | .retire d r => (q.port d r).retired = false ∧ ∀ s, (q.port d r).report s = a.total d s
  | .consume d r => (q.port d r).done < (q.port d r).tail
  | .issue d s => (q.link d s).published < a.total d s ∧
      (q.link d s).issued + 2 ≤ (q.link d s).published ∧
      ∀ r, (q.port d r).report s = (q.link d s).published
  | .apply d s => (q.link d s).applied < (q.link d s).issued
  | .exit d => q.exited d = false ∧ ∀ r, (q.port d r).retired = true

/-- All submitted work has drained. There is deliberately no final RDMA
flush obligation. The last reservation still bounds unreclaimed input. -/
structure Complete (a : Input) (q : Cut) : Prop where
  joined : ∀ s, q.joined s = true
  links : ∀ d s, (q.link d s).ready = a.total d s ∧ (q.link d s).sent = a.total d s ∧
    (q.link d s).published = a.total d s ∧ (q.link d s).applied = (q.link d s).issued ∧
    a.total d s ≤ (q.link d s).applied + 4
  reports : ∀ d r s, (q.port d r).report s = a.total d s
  posted : ∀ d r, (q.port d r).postedInputs = (q.port d r).seen
  retired : ∀ d r, (q.port d r).retired = true
  exited : ∀ d, q.exited d = true
  windows : ∀ d r, (q.port d r).tail = a.rows d r ∧
    (q.port d r).done = a.rows d r ∧ (q.port d r).head = a.rows d r

variable {a : Input} {q : Cut}

theorem waitingLive (v : Valid a q) {d s} (pending : (q.link d s).published < a.total d s) :
    q.exited d = false ∧ ∀ r, (q.port d r).retired = false := by
  have live (r : R) : (q.port d r).retired = false := by
    cases hr : (q.port d r).retired with
    | false => rfl
    | true =>
      have h := ((v.owners d r).ended hr).2.2 s
      have := v.inspected d r s
      omega
  refine ⟨?_,live⟩
  cases h : q.exited d
  · rfl
  · have := v.stopped d h 0
    rw [live] at this
    contradiction

/-- Even a reader with no output space demand from its own mask performs
the two-slot reservation test. D6 supplies room from a drained ring. -/
theorem Port.Bounds.drain {d r x} (b : Port.Bounds a d r x)
    (caught : ¬ x.done < x.tail) :
    x.done = x.tail ∧ x.room ∧ (x.tail = a.rows d r → x.head = a.rows d r) := by
  obtain ⟨w,hist,tail,done,head⟩ := b.window
  have inv := N9.Batching.reachable (a.policy_valid d r) hist
  have obs := inv.observed
  have lag := inv.lag
  have thr := (a.policy_valid d r).2
  refine ⟨by omega,by unfold Port.room; omega,?_⟩
  intro full
  have finish : w.done = (a.policy d r).total := by
    change w.done = a.rows d r
    omega
  exact head.trans (reclaimed (a.policy_valid d r) hist finish).1

theorem caughtUp (v : Valid a q) (idle : ∀ k, ¬ Ready a q k) (d r s) :
    (q.port d r).report s = (q.link d s).published := by
  have room := ((v.owners d r).drain (idle (.consume d r))).2.1
  exact Nat.le_antisymm (v.inspected d r s)
    (Nat.le_of_not_gt fun gap => idle (.forward d r) ⟨room,s,gap⟩)

/-- At most one unsubmitted ticket and one unreclaimed published ticket
can remain on an unfinished chain at a silent cut. -/
theorem packRoom (v : Valid a q) (idle : ∀ k, ¬ Ready a q k) (d s)
    (pending : (q.link d s).ready < a.total d s) :
    (q.link d s).ready < (q.link d s).applied + 4 := by
  have b := (v.links d s).submitted
  have c := (v.links d s).visible
  have near : (q.link d s).ready < (q.link d s).sent + 2 := by
    exact Nat.lt_of_not_ge fun h => idle (.send d s) ⟨by omega,.inl h⟩
  have landed := Nat.le_of_not_gt (show ¬ (q.link d s).published < (q.link d s).sent
    from idle (.deliver d s))
  have applied := Nat.le_of_not_gt (show ¬ (q.link d s).applied < (q.link d s).issued
    from idle (.apply d s))
  have small : (q.link d s).published < (q.link d s).issued + 2 :=
    Nat.lt_of_not_ge fun h => idle (.issue d s) ⟨by omega,h,fun r => caughtUp v idle d r s⟩
  omega

theorem noStall (v : Valid a q) (idle : ∀ k, ¬ Ready a q k) : Complete a q := by
  have joined (s) : q.joined s = true := by
    cases h : q.joined s
    · exact (idle (.pack s) ⟨h,fun d => packRoom v idle d s⟩).elim
    · rfl
  have sent (d s) : (q.link d s).sent = a.total d s := by
    have full := v.packed s (joined s) d
    have hb := (v.links d s).submitted
    have stop : ¬ (q.link d s).sent < (q.link d s).ready :=
      fun behind => idle (.send d s) ⟨behind,.inr full⟩
    omega
  have pub (d s) : (q.link d s).published = a.total d s :=
    (Nat.le_antisymm (v.links d s).visible (Nat.le_of_not_gt (idle (.deliver d s)))).trans (sent d s)
  have reported (d r s) := (caughtUp v idle d r s).trans (pub d s)
  have retired (d r) : (q.port d r).retired = true := by
    cases h : (q.port d r).retired
    · exact (idle (.retire d r) ⟨h,reported d r⟩).elim
    · rfl
  refine ⟨joined,?_,reported,?_,retired,?_,?_⟩
  · intro d s
    have full := v.packed s (joined s) d
    have limit := (v.links d s).reserved
    exact ⟨full,sent d s,pub d s,Nat.le_antisymm (v.links d s).landed
      (Nat.le_of_not_gt (idle (.apply d s))),by omega⟩
  · intro d r
    exact Nat.le_antisymm (v.owners d r).posted (Nat.le_of_not_gt (idle (.post d r)))
  · intro d
    cases h : q.exited d
    · exact (idle (.exit d) ⟨h,retired d⟩).elim
    · rfl
  · intro d r
    have ended := ((v.owners d r).ended (retired d r)).2.1
    obtain ⟨done,_,flush⟩ := (v.owners d r).drain (idle (.consume d r))
    exact ⟨ended,done.trans ended,flush ended⟩

#assert_proof_axioms noStall
end Q1.Progress
