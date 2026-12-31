import CommVerify.Readers.Reuse

namespace CommVerify.Readers.History

/-- A chronological credit history. The finish cut includes all accesses
required by this reader at that ticket, in the caller's time domain. -/
structure Config (n : Nat) where
  count : Nat
  chunk : Nat
  finish : Fin n → Nat → Nat

structure Issue (n : Nat) where
  pre : Credit n
  post : Credit n
  done : Fin n → Nat
  sent : Nat

structure State (n : Nat) where
  cell : Credit n := {}
  done : Fin n → Nat := fun _ => 0
  seen : Fin n → List Nat := fun _ => [0]
  clock : Nat := 0
  issues : List (Issue n) := []

inductive Action (n : Nat) where
  | complete (reader : Fin n) (ticket : Nat)
  | report (reader : Fin n) (value : Nat)
  | retire (reader : Fin n)
  | flag (reader : Fin n) (retired : Bool)
  | load (reader : Fin n) (head : Nat)
  | commit (cut : Nat)

variable {n : Nat} (g : Config n)

/-- A load may select a stale entry but never an unreported intermediate
value. Flag and head are distinct actions. A nonadvancing scan records
no grant, including a scan in which all readers were retired. -/
def tick (a : Action n) (s : State n) : Option (State n) :=
  match a with
  | .complete r q =>
    if s.done r = q ∧ q < g.count then
      some { s with done := Completion.bind s.done r (q+1),
                    clock := max s.clock (g.finish r q + 1) }
    else none
  | .report r k =>
    if k = s.done r then
      (s.cell.report r k).map fun t =>
        { s with cell := t, seen := Completion.bind s.seen r (k :: s.seen r) }
    else none
  | .retire r =>
    (s.cell.retire r (decide (s.done r = g.count))).map fun t => { s with cell := t }
  | .flag r v =>
    if r.val = s.cell.cursor then
      (s.cell.coordinate .minimum g.chunk (.retired v)).map fun t => { s with cell := t }
    else none
  | .load r k =>
    if r.val = s.cell.cursor ∧ k ∈ s.seen r then
      (s.cell.coordinate .minimum g.chunk (.head k)).map fun t => { s with cell := t }
    else none
  | .commit atCut =>
    if s.clock ≤ atCut then
      (s.cell.coordinate .minimum g.chunk .finish).map fun t =>
        { s with cell := t, clock := atCut, issues := if s.cell.head < t.head then
            ⟨s.cell, t, s.done, atCut⟩ :: s.issues else s.issues }
    else none

def Before (done : Fin n → Nat) (cut : Nat) :=
  ∀ r q, q < done r → g.finish r q < cut

theorem Before.weaken {done : Fin n → Nat} {a b : Nat}
    (h : Before g done a) (le : a ≤ b) : Before g done b :=
  fun r q lt => Nat.lt_of_lt_of_le (h r q lt) le

structure Certified (i : Issue n) : Prop where
  safe : i.pre.Sound g.count i.done
  update : i.pre.coordinate .minimum g.chunk .finish = some i.post
  advances : i.pre.head < i.post.head
  earlier : Before g i.done i.sent

structure Invariant (s : State n) : Prop where
  valid : s.cell.Sound g.count s.done
  earlier : Before g s.done s.clock
  saved : ∀ i ∈ s.issues, Certified g i

variable {g} {s t : State n}

theorem start : Invariant g {} :=
  ⟨Credit.sound_initial _,fun _ _ lt => False.elim (Nat.not_lt_zero _ lt), by simp⟩

theorem step (pos : 0 < g.chunk) (inv : Invariant g s)
    {a : Action n} (edge : tick g a s = some t) : Invariant g t := by
  obtain ⟨hs, prior, saved⟩ := inv
  cases a with
  | complete r q =>
    simp only [tick] at edge
    split at edge
    · rename_i h
      cases edge
      refine ⟨hs.advance ?_ ?_, ?_, saved⟩
      · intro j
        by_cases e : j = r
        · subst j; simp [h.1]
        · simp [Completion.bind,e]
      · intro j
        by_cases e : j = r
        · subst j; simp; omega
        · simpa [Completion.bind,e] using hs.doneBound j
      · intro j k lt
        by_cases e : j = r
        · subst j
          simp only [Completion.bind_same] at lt
          by_cases eq : k = q
          · subst k; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
          exact Nat.lt_of_lt_of_le (prior r k (by omega)) (Nat.le_max_left _ _)
        · have h' : k < s.done j := by simpa [Completion.bind,e] using lt
          exact Nat.lt_of_lt_of_le (prior j k h') (Nat.le_max_left _ _)
    · contradiction
  | report r k =>
    simp only [tick] at edge
    split at edge
    · rename_i eq
      obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp edge
      exact ⟨hs.report (Nat.le_of_eq eq) h, prior, saved⟩
    · contradiction
  | retire r =>
    obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp edge
    exact ⟨hs.retire (by simp) h,prior,saved⟩
  | flag r v =>
    simp only [tick] at edge
    split at edge
    · obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp edge
      exact ⟨(hs.coordinate pos h).1,prior,saved⟩
    · contradiction
  | load r k =>
    simp only [tick] at edge
    split at edge
    · obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp edge
      exact ⟨(hs.coordinate pos h).1,prior,saved⟩
    · contradiction
  | commit cut =>
    simp only [tick] at edge
    split at edge
    · rename_i le
      obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp edge
      have early := Before.weaken g prior le
      refine ⟨(hs.coordinate pos h).1,early,?_⟩
      simp only
      split
      · rename_i inc
        intro i m
        rcases List.mem_cons.mp m with rfl | prev
        · exact ⟨hs,h,inc,early⟩
        exact saved i prev
      · exact saved
    · contradiction

theorem valid {as : List (Action n)} (pos : 0 < g.chunk)
    (run : replay (tick g) as {} = some t) : Invariant g t := by
  have reach := replay_reachable (tick g) .initial run
  exact reach.invariant start (by rintro _ _ ⟨a,edge⟩ h; exact step pos h edge)

theorem covered {i : Issue n} (h : Certified g i) (pos : 0 < g.chunk)
    (r : Fin n) {q : Nat} (lt : q < i.post.head) : g.finish r q < i.sent :=
  h.earlier r q (Nat.lt_of_lt_of_le lt ((h.safe.coordinate pos h.update).1.headBound r))

theorem stopped {as : List (Action n)} (pos : 0 < g.chunk)
    (run : replay (tick g) as {} = some t) (out : t.cell.stopped = true) :
    ∀ r, t.done r = g.count := (valid pos run).valid.exitAtEnd out

#assert_proof_axioms valid
#assert_proof_axioms covered
#assert_proof_axioms stopped
end CommVerify.Readers.History
