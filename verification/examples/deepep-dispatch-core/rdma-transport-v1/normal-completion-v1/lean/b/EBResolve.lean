import EBFinish
import EBWTails

/-! Only actual receives and sampled heads need sources. A later cached
head can equal an earlier actual return, even after further reads. -/
namespace Q1.Progress.Output.Evening.Receive
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (State Step Event Inputs)

variable {a : Input} {u : Run a} {d : D} {r : R} {i j k m n : Nat}

/-- Event-specific, historical NVL sources. -/
structure Sources (u : Run a) (d : D) (n : Nat) : Prop where
  tail : ∀ r i b, i < n → Start u d r i b → ∃ k, k ≤ i ∧ posted u d r k = b
  head : ∀ r i g, i < n → u.event d r i = some (.readNvlHead g) →
    ∃ k, k ≤ i ∧ returned u d r k = g

private theorem sample {x y : State} {cfg : Inputs} (edge : Step cfg x (.readNvlHead j) y) :
    x.phase = .nvlRoom ∧ ¬ x.hasNvlRoom cfg := by
  cases edge with
  | readNvlHead phase full _ => exact ⟨phase,full⟩

theorem actualHead (hit : u.event d r i = some (.readNvlHead j)) :
    j = min (u.values i (.nvlHead d r) 0) (returned u d r i) := by
  obtain ⟨phase,full⟩ := sample (u.emitted hit)
  obtain ⟨site,live⟩ := (u.logged d r i).mp (by rw [hit];rfl)
  simp [ownerSite,Forward.waiting,phase] at site
  unfold Run.owner at phase full live
  simp [Run.event,site,Site.port,Endpoint.event,Forward.waiting,phase,live,
    Endpoint.action,Forward.action,full] at hit
  exact hit.symm

theorem resolve
    (tail : ∀ r i, i < n → ∃ j, j ≤ i ∧ posted u d r j = u.values i (.nvlTail d r) 0)
    (head : ∀ r i, i < n → ∃ j, j ≤ i ∧ ((u.state j).endp d r).window.head =
      u.values i (.nvlHead d r) 0) : Sources u d n := by
  constructor
  · intro r i b hi x
    obtain ⟨k,le,eq⟩ := tail r i hi
    exact ⟨k,le,by rw [x.value,← eq,Nat.min_eq_left (postedMono u d r _ _ le)]⟩
  · intro r i g hi hit
    obtain ⟨k,le,eq⟩ := head r i hi
    have bound : returned u d r k ≤ returned u d r i := ((u.grows le).port d r).head
    change returned u d r k = _ at eq
    exact ⟨k,le,by rw [actualHead hit,← eq,Nat.min_eq_left bound]⟩

private theorem cacheStep {x y : State} {e : Event} {cfg : Inputs} (edge : Step cfg x e y) :
    y.nvlHead = x.nvlHead ∨ e = .readNvlHead y.nvlHead := by
  cases edge <;> first | exact .inl rfl | exact .inr rfl

theorem cached (cold : u.state 0 = World.initial a) (reads : Sources u d n)
    (r) (le : i ≤ n) :
    ∃ k, k ≤ i ∧ returned u d r k = (u.owner d r i).nvlHead := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,by rw [returned,Run.owner,cold];rfl⟩
  | succ i ih =>
    have keep (same : (u.owner d r (i+1)).nvlHead = (u.owner d r i).nvlHead) :
        ∃ k, k ≤ i+1 ∧ returned u d r k = (u.owner d r (i+1)).nvlHead := by
      obtain ⟨k,ki,h⟩ := ih (by omega)
      exact ⟨k,by omega,h.trans same.symm⟩
    cases log : u.event d r i with
    | none => exact keep (congrArg State.nvlHead (u.ignored log))
    | some e =>
      rcases cacheStep (u.emitted log) with same|eq
      · exact keep same
      · obtain ⟨k,ki,h⟩ := reads.head r i _ le (log.trans (congrArg some eq))
        exact ⟨k,by omega,h⟩

theorem paid {q : Q} (cold : u.state 0 = World.initial a) (reads : Sources u d n)
    (size : q.n = taken u d r n) (batch : q.stop = stop u d r n) (le : i ≤ n) :
    (u.owner d r i).nvlHead = 0 ∨ q.paid (u.owner d r i).nvlHead := by
  obtain ⟨k,ki,h⟩ := cached cold reads r le
  obtain ⟨m,mk,eq⟩ := headDone cold d r k
  rw [← h,← eq]
  rcases Nat.eq_zero_or_pos (taken u d r m) with z|pos
  · exact .inl z
  · have mn := Nat.le_trans mk (Nat.le_trans ki le)
    exact .inr ⟨pos,by rw [size];exact takenMono u d r m n mn,
      by rw [batch];exact atCut cold mn pos⟩

theorem endpoint (cold : u.state 0 = World.initial a) (reads : Sources u d n)
    (lt : j < taken u d r n) :
    stop u d r n j ∈ (Walk.batches u d r n).map Chain.Batch.tail := by
  obtain ⟨pos,_,_,_,l,_,lf,fn,ask,_⟩ := partition cold lt
  obtain ⟨k,kl,eq⟩ := reads.tail r l _ (Nat.lt_trans lf fn) ask
  rw [← eq]
  exact Walk.published cold d r (n := n) (by omega) (by omega)

#assert_proof_axioms resolve
#assert_proof_axioms cached
#assert_proof_axioms paid
#assert_proof_axioms endpoint
#print axioms resolve
#print axioms paid
end Q1.Progress.Output.Evening.Receive
