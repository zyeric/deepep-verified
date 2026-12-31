import F2Unique
import F2Joint

/-! Optional per-address acquisition evidence. The base prefix accepts
interval samples. Ordered release/acquire and an actual RF source for
each load rule out regressing cached tails on that column. -/
namespace ForwardCredit.Tails
open CommVerify CommVerify.EventGraph
open N9.ForwarderBatch (Event Source)

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {r : Fin n} {j l : Fin fs.length} {k h : Nat} {op : Action n}
  {E A : Type} {p : Program E A Nat} {v : Execution E Nat}

def load (g : Spec n) (r : Fin n) (k : Nat) : Action n :=
  .reader r (.pollSource g.key.source (some k))

/-- The two program-order premises are local, one per participant.
The RF inventory names an earlier frame or the initializer. No sample
monotonicity is required. -/
structure Line (g : Spec n) (r : Fin n) (fs : List (Frame n))
    (p : Program E A Nat) (v : Execution E Nat) where
  init : E
  site : Fin fs.length → E
  zero : p.initializes init ∧ p.writeValue init = 0
  store : ∀ i k, (fs.get i).action = .post k →
    ¬p.initializes (site i) ∧ p.address (site i) = p.address init ∧
    p.release (site i) ∧ p.writeValue (site i) = k
  writes : ∀ i j k h, i.val < j.val → (fs.get i).action = .post k →
    (fs.get j).action = .post h → p.programOrder (site i) (site j)
  reads : ∀ i j k h, i.val < j.val → (fs.get i).action = load g r k →
    (fs.get j).action = load g r h → p.programOrder (site i) (site j)
  poll : ∀ i k, (fs.get i).action = load g r k →
    p.access (site i) = .read ∧ v.readValue (site i) = k ∧ p.acquire (site i) ∧
    (v.readsFrom (site i) = init ∨ ∃ j h, j.val < i.val ∧ (fs.get j).action = .post h ∧
      v.readsFrom (site i) = site j ∧ p.scopeCompatible (site j) (site i))

private theorem postAt (step : Step g s (.post k) t) :
    s.published ≤ k ∧ t.published = k := by
  cases step with
  | post advance _ => exact ⟨advance,rfl⟩

theorem ordered (valid : Valid g) (run : Run g s fs) (ok : Consistent p v)
    (line : Line g r fs p v) (earlier : j.val < l.val)
    (left : (fs.get j).action = load g r k) (right : (fs.get l).action = load g r h) :
    k ≤ h := by
  obtain ⟨read,data,acquire,choice⟩ := line.poll j k left
  obtain ⟨next,more,_,later⟩ := line.poll l h right
  have w1 := ok.rfIsWrite read
  have w2 := ok.rfIsWrite next
  have a := data.symm.trans (ok.valueAgreement read)
  have b := more.symm.trans (ok.valueAgreement next)
  rcases choice with init|⟨x,i,_,store,rf,scope⟩
  · rw [init,line.zero.2] at a
    omega
  have first := line.store x i store
  rw [rf,first.2.2.2] at a
  rw [rf] at w1
  have signal : v.cause (line.site x) (line.site j) := by
    rw [←rf] at scope ⊢
    exact ok.directSyncCausal read (rf.symm ▸ first.2.2.1) acquire scope
  have exclude := ok.noOlderSource next (ok.causeTrans signal
    (ok.programOrderCausal (line.reads j l _ _ earlier left right)))
  rcases later with z|⟨y,u,_,write,id,_⟩
  · rw [z] at exclude w2
    exact False.elim (exclude (ok.initializationCoherent w2 w1 first.2.1.symm line.zero.1 first.1))
  have second := line.store y u write
  rw [id,second.2.2.2] at b
  rcases Nat.lt_trichotomy x.val y.val with lt|eq|gt
  · have xs := run.edge_at x
    have ys := run.edge_at y
    rw [store] at xs
    rw [write] at ys
    have bound := between run State.published
      (fun reach edge => (monotoneControl valid reach edge).2.2.2.1) lt
    have low := (postAt xs).2
    have high := (postAt ys).1
    omega
  · rw [Fin.ext eq] at store
    have same := Action.post.inj (store.symm.trans write)
    omega
  rw [id] at exclude w2
  exact False.elim (exclude (ok.causalWritesCoherent w2 w1 (second.2.1.trans first.2.1.symm)
    (ok.programOrderCausal (line.writes y x _ _ gt write store))))

private theorem updated (step : Step g s op t)
    (was : (s.lane r).rdmaTail g.key.source ≠ k) (now : (t.lane r).rdmaTail g.key.source = k) :
    op = load g r k := by
  cases step with
  | @reader i e u edge _ =>
    by_cases eq : r = i
    · subst i
      have tail : u.rdmaTail g.key.source = k := by simpa [State.forward] using now
      cases edge with
      | @poll sample _ _ =>
        by_cases col : g.key.source = (s.lane r).candidate
        · cases sample with
          | none => exact False.elim (was (by simpa [N9.ForwarderBatch.State.polled,
              N9.ForwarderBatch.State.polledTail,col] using tail))
          | some value =>
            have seen : value = k := by simpa [N9.ForwarderBatch.State.polled,N9.ForwarderBatch.State.polledTail,col] using tail
            simp [load,col,seen]
        exact False.elim (was (by simpa [N9.ForwarderBatch.State.polled,col] using tail))
      | _ => exact False.elim (was tail)
    exact False.elim (was (by simpa [State.forward,eq] using now))
  | _ => exact False.elim (was now)

private theorem readAt (step : Step g s (load g r k) t) :
    (t.lane r).rdmaTail g.key.source = k := by
  unfold load at step
  cases step with
  | reader edge _ =>
    generalize eq : Event.pollSource _ _ = ev at edge
    cases edge with
    | @poll sample _ _ =>
      obtain ⟨col,value⟩ := Event.pollSource.inj eq
      subst sample
      simp [State.forward,N9.ForwarderBatch.State.polled,
        N9.ForwarderBatch.State.polledTail,col]
    | _ => contradiction

/-- The last real load, even when multiple polls return the same
value. Using a cached value does not itself create a load. -/
theorem cachedOrigin (run : Run g s fs) (pos : 0 < (s.lane r).rdmaTail g.key.source) :
    ∃ i, (fs.get i).action = load g r ((s.lane r).rdmaTail g.key.source) ∧
      ∀ j k, (fs.get j).action = load g r k → j.val ≤ i.val := by
  induction run with
  | initial => contradiction
  | @append u w ys op prior step ih =>
    by_cases here : ∃ k, op = load g r k
    · obtain ⟨k,rfl⟩ := here
      refine ⟨⟨ys.length,by simp⟩,by simp [readAt step],?_⟩
      intro j _ _
      exact Nat.le_of_lt_succ (by simpa using j.isLt)
    have eq : (u.lane r).rdmaTail g.key.source = (w.lane r).rdmaTail g.key.source := by
      apply Classical.byContradiction
      intro ne
      exact here ⟨_,updated step ne rfl⟩
    rw [←eq] at pos
    obtain ⟨i,tag,last⟩ := ih pos
    refine ⟨⟨i.val,by simp; omega⟩,?_,?_⟩
    · simpa [List.get_eq_getElem,List.getElem_append_left i.isLt,eq] using tag
    intro j k taken
    by_cases earlier : j.val < ys.length
    · exact last ⟨j.val,earlier⟩ k (by
        simpa [List.get_eq_getElem,List.getElem_append_left earlier] using taken)
    have h := j.isLt
    simp at h
    have same : j.val = ys.length := by omega
    exact False.elim (here ⟨k,by simpa [List.get_eq_getElem,same] using taken⟩)

theorem lawful (valid : Valid g) (run : Run g s fs) (ok : Consistent p v)
    (line : Line g r fs p v) (atJ : (fs.get j).action = load g r k) :
    ((fs.get j).before.lane r).rdmaTail g.key.source ≤ k := by
  let value := ((fs.get j).before.lane r).rdmaTail g.key.source
  rcases Nat.eq_zero_or_pos value with z|pos
  · exact Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)
  have prior := run.before_at j
  obtain ⟨a,earlier,_⟩ := cachedOrigin prior pos
  have lt : a.val < j.val := Nat.lt_of_lt_of_le a.isLt (by simp)
  exact ordered valid run ok line (j:=⟨a.val,Nat.lt_trans lt j.isLt⟩) lt
    (by simpa [List.get_eq_getElem,value] using earlier) atJ

private theorem healthyStep (valid : Valid g) (run : Run g s fs)
    (holds : ∀ a ∈ fs, ∀ k, a.action = load g r k →
      (a.before.lane r).rdmaTail g.key.source ≤ k) :
    (s.lane r).rdmaHead g.key.source ≤ (s.lane r).rdmaTail g.key.source := by
  induction run with
  | initial => exact Nat.le_refl _
  | @append a b ys x prior edge ih =>
    have start := ih (fun z mem => holds z (List.mem_append_left _ mem))
    have final := holds ⟨a,x,b⟩ (by simp)
    cases edge with
    | @reader j e u step _ =>
      by_cases eq : r = j
      · subst j
        simp only [State.forward,Completion.bind_same]
        apply N9.ForwarderBatch.cache_column_step
          (N9.ForwarderBatch.reached_invariant ((invariant valid prior.reachable).localRun r))
          step _ start
        exact fun k same => final k (congrArg (Action.reader r) same)
      simpa [State.forward,eq] using start
    | _ => exact start

theorem healthy (valid : Valid g) (run : Run g s fs) (ok : Consistent p v)
    (line : Line g r fs p v) :
    (s.lane r).rdmaHead g.key.source ≤ (s.lane r).rdmaTail g.key.source := by
  apply healthyStep valid run
  intro a mem k tag
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  exact lawful valid run ok line tag

theorem both {d : Joint.Link n} {a : Joint.System n} {xs : List (Joint.PairFrame n)}
    (valid : d.Valid) (run : Joint.Prefix d a xs) (ok : Consistent p v)
    (line : ∀ src, Line (d.column src) r (xs.map (Joint.takeColumn src)) p v) :
    ((a 0).lane r).cacheHealthy := by
  intro col
  have h := healthy (valid col) ((Joint.project run).2 col) ok (line col)
  rw [(Joint.project run).1 col] at h
  exact h

#assert_proof_axioms cachedOrigin
#assert_proof_axioms ordered
#assert_proof_axioms lawful
#assert_proof_axioms healthy
#assert_proof_axioms both
end ForwardCredit.Tails
