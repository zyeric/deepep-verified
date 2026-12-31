import ProgressSender

namespace Q1.Progress

/-- Weak fairness schedules an attempt, which can fail. -/
def Weak (pending fires : Nat → Prop) : Prop :=
  ∀ i, (∀ j, i ≤ j → pending j) → ∃ j, i ≤ j ∧ fires j

theorem Weak.later {P Q} (h : Weak P Q) {i} (active : ∀ j, i ≤ j → P j) (n : Nat) :
    ∃ j, i ≤ j ∧ n ≤ j ∧ Q j := by
  obtain ⟨j,late,q⟩ := h (max i n) (fun j hj => active j (by omega))
  exact ⟨j,by omega,by omega,q⟩

namespace Tx

variable {a : Input} {s : S} {x : Nat → Tx} {head : Nat → D → Nat}

structure Same (a : Input) (s : S) (x y : Tx) : Prop where
  packed : ∀ t, t < a.count s → x.packed t = y.packed t
  claimed : ∀ d i, i < a.total d s → ((x.lane d).claimed i ↔ (y.lane d).claimed i)
  covered : ∀ d i, i < a.total d s → ((x.lane d).board.covers i ↔ (y.lane d).board.covers i)

/-- A successful CAS makes one irreversible claim for this ticket, even
after release. A failed CAS contributes nothing. No lock fairness assumed. -/
theorem settle (a : Input) (s : S) (m : ∀ i, (x i).Grows (x (i+1))) :
    ∃ n, ∀ i j, n ≤ i → n ≤ j → Same a s (x i) (x j) := by
  have p : Fixed (fun i => fun t : Fin (a.count s) => (x i).packed t.val) :=
    Fixed.fin fun t => Fixed.bool fun i => (m i).packed _
  have claim (d : D) :
      Fixed (fun i => fun t : Fin (a.total d s) => decide (((x i).lane d).claimed t.val)) :=
    Fixed.fin fun t => Fixed.bool fun i h =>
      decide_eq_true (((m i).lane d).claimed _ (of_decide_eq_true h))
  have cover (d : D) : Fixed (fun i => fun t : Fin (a.total d s) =>
      decide (((x i).lane d).board.covers t.val)) :=
    Fixed.fin fun t => Fixed.bool fun i h =>
      decide_eq_true (((m i).lane d).marked _ (of_decide_eq_true h))
  obtain ⟨n,hp⟩ := p
  have rank (d : D) : Eventually fun k => ∀ i j, k ≤ i → k ≤ j →
      ∀ t, t < a.total d s →
        (((x i).lane d).claimed t ↔ ((x j).lane d).claimed t) ∧
        (((x i).lane d).board.covers t ↔ ((x j).lane d).board.covers t) := by
    obtain ⟨u,hu⟩ := claim d
    obtain ⟨v,hv⟩ := cover d
    refine ⟨max u v,fun k hk i j hi hj t ht => ?_⟩
    have c := congrFun (hu i j (by omega) (by omega)) ⟨t,ht⟩
    have b := congrFun (hv i j (by omega) (by omega)) ⟨t,ht⟩
    exact ⟨by simpa using c,by simpa using b⟩
  obtain ⟨k,hk⟩ := Eventually.fin _ rank
  refine ⟨max n k,fun i j hi hj => ⟨?_,?_,?_⟩⟩
  · exact fun t ht => congrFun (hp i j (by omega) (by omega)) ⟨t,ht⟩
  · exact fun d t ht => (hk k (Nat.le_refl _) d i j (by omega) (by omega) t ht).1
  · exact fun d t ht => (hk k (Nat.le_refl _) d i j (by omega) (by omega) t ht).2

/-- Local attempt interfaces. The first uses a stable reread. The
second is just a scheduled CAS/holder instruction, possibly losing. -/
structure Attempts (a : Input) (s : S) (head : Nat → D → Nat) (x : Nat → Tx) : Prop where
  start : ∀ t, t < a.count s →
    Weak (fun i => (x i).packed t = false ∧ (x i).prior a s t)
      (fun i => x (i+1) = (x i).attempt a s (head i) (.start t (head i)))
  mark : ∀ t d, t ∈ a.tokens d s →
    Weak (fun i => (x i).packed t = true ∧ ¬ ((x i).lane d).board.covers (a.ticket d s t))
      (fun i => x (i+1) = (x i).attempt a s (head i) (.mark t d))

variable {n : Nat}

theorem noHolder (v : ∀ i, (x i).Sound a s (head i))
    (credits : ∀ i d, head i d ≤ ((x i).lane d).board.ready)
    (fixed : ∀ i j, n ≤ i → n ≤ j → Same a s (x i) (x j))
    (fair : Attempts a s head x) (i : Nat) (late : n ≤ i) (d) :
    ((x i).lane d).held = none := by
  cases h : ((x i).lane d).held with
  | none => rfl
  | some k =>
    obtain ⟨⟨t,hit,packed,rfl⟩,miss⟩ := ((v i).lane d).holder _ h
    have valid := ((a.mem d s t).mp hit).1
    have bound := a.ticket_lt hit
    have stable (j) (hj : n ≤ j) :
        (x j).packed t = true ∧ ¬ ((x j).lane d).board.covers (a.ticket d s t) :=
      ⟨((fixed j i hj late).packed t valid).trans packed,
        fun seen => miss (((fixed j i hj late).covered d _ bound).mp seen)⟩
    obtain ⟨j,hj,step⟩ := fair.mark t d hit n stable
    have owner := ((fixed i j late hj).claimed d _ bound).mp (.inl h)
    have release := ((v j).lane d).release (credits j d) ((v j).room d)
      (owner.resolve_right (stable j hj).2)
    have bad := (stable (j+1) (by omega)).2
    rw [step] at bad
    exact (bad (by simpa [attempt,hit,(stable j hj).1] using release.1)).elim

theorem marked (v : ∀ i, (x i).Sound a s (head i))
    (credits : ∀ i d, head i d ≤ ((x i).lane d).board.ready)
    (fixed : ∀ i j, n ≤ i → n ≤ j → Same a s (x i) (x j))
    (fair : Attempts a s head x) (i) (late : n ≤ i) (t) (packed : (x i).packed t = true) :
    (x i).done a s t := by
  refine ⟨packed,?_⟩
  intro d hit
  apply Classical.byContradiction
  intro miss
  have valid := ((a.mem d s t).mp hit).1
  have bound := a.ticket_lt hit
  have stable (j) (hj : n ≤ j) :
      (x j).packed t = true ∧ ¬ ((x j).lane d).board.covers (a.ticket d s t) :=
    ⟨((fixed j i hj late).packed t valid).trans packed,
      fun seen => miss (((fixed j i hj late).covered d _ bound).mp seen)⟩
  obtain ⟨j,hj,step⟩ := fair.mark t d hit n stable
  have free := noHolder v credits fixed fair j hj d
  have held : ((x (j+1)).lane d).held = some (a.ticket d s t) := by
    rw [step]
    simp [attempt,hit,(stable j hj).1,Lane.mark,(stable j hj).2,free]
  rw [noHolder v credits fixed fair (j+1) (by omega)] at held
  contradiction

/-- Every hit of the earliest unjoined raw token is exactly at that
destination's first hole. The ordinal may differ between the two hits. -/
theorem firstHole {y : Tx} {h : D → Nat} (v : y.Sound a s h) {t}
    (before : ∀ u, u < t → y.done a s u) (waiting : y.packed t = false)
    {d} (hit : t ∈ a.tokens d s) : a.ticket d s t = (y.lane d).board.ready := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro behind
    obtain ⟨u,old,lt,pos⟩ := a.earlier hit behind
    have covered := (before _ lt).2 _ old
    rw [pos] at covered
    exact (v.lane d).firstHole covered
  · apply Nat.le_of_not_gt
    intro advanced
    obtain ⟨u,old,packed,pos⟩ := (v.lane d).marked _ (.inl advanced)
    have eq : u = t := by
      have e := a.lookup old
      simp only [pos] at e
      exact e.symm.trans (a.lookup hit)
    subst u
    exact Bool.false_ne_true (waiting.symm.trans packed)

/-- Strong induction is the earliest-token argument, including zero-mask
tokens. An incomplete source cannot have room in every unfinished column
on a suffix where all jobs have stopped making effective progress. -/
theorem finish (v : ∀ i, (x i).Sound a s (head i))
    (credits : ∀ i d, head i d ≤ ((x i).lane d).board.ready)
    (m : ∀ i, (x i).Grows (x (i+1))) (fair : Attempts a s head x)
    (room : Eventually fun i => ∀ d, ((x i).lane d).board.ready < a.total d s →
      ((x i).lane d).board.ready < head i d + 4) :
    Eventually fun i => (x i).joined a s = true := by
  obtain ⟨k,h⟩ := settle a s m
  obtain ⟨u,available⟩ := room
  let start := max k u
  have fixed (i j) (hi : start ≤ i) (hj : start ≤ j) := h i j (by unfold start at hi; omega)
    (by unfold start at hj; omega)
  have all (t : Nat) (valid : t < a.count s) : ∀ i, start ≤ i → (x i).done a s t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro i hi
      apply marked v credits fixed fair i hi
      cases p : (x i).packed t
      · have before (j) (hj : start ≤ j) (z : Nat) (hz : z < t) :=
          ih z hz (by omega) j hj
        have prior (j) (hj : start ≤ j) : (x j).prior a s t :=
          fun z hz _ => before j hj z (List.mem_range.mp hz)
        have waiting (j) (hj : start ≤ j) := ((fixed j i hj hi).packed t valid).trans p
        obtain ⟨j,hj,step⟩ := fair.start t valid start fun j hj => ⟨waiting j hj,prior j hj⟩
        have grant : fits a s t ((x j).sample a s (head j) t (head j)) := by
          intro d hit
          have eq := firstHole (v j) (before j hj) (waiting j hj) hit
          have limit := a.ticket_lt hit
          have openSlot := available j (by unfold start at hj; omega) d (by omega)
          unfold sample
          dsimp only
          split
          · rw [Nat.min_self]; omega
          · rename_i blocked
            exact Nat.lt_of_not_ge fun full => blocked ⟨hit,full⟩
        have bad := waiting (j+1) (by omega)
        rw [step] at bad
        simp [attempt,valid,waiting j hj,prior j hj,reserve,grant] at bad
      · rfl
  exact ⟨start,fun i hi => decide_eq_true fun t ht => all _ (List.mem_range.mp ht) i hi⟩

#assert_proof_axioms firstHole
#assert_proof_axioms noHolder
#assert_proof_axioms finish
end Tx
end Q1.Progress
