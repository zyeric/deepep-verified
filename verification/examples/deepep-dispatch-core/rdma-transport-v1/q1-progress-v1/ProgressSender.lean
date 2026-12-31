import ProgressLane

namespace Q1.Progress

/-! The warp is identified by its original position in the channel. A
successful start models the payload join after *all* participating heads
permit the token. Each routed lane can subsequently contend separately. -/

structure Tx where
  packed : Nat → Bool := fun _ => false
  lane : D → Lane := fun _ => {}
  cache : D → W → Nat := fun _ _ => 0

inductive TxOp
  | rest
  | start (t : Nat) (observation : D → Nat)
  | mark (t : Nat) (d : D)

namespace Tx

def done (x : Tx) (a : Input) (s : S) (t : Nat) : Prop :=
  x.packed t = true ∧
    ∀ d, t ∈ a.tokens d s → (x.lane d).board.covers (a.ticket d s t)
instance (x : Tx) (a : Input) (s t) : Decidable (x.done a s t) := by
  unfold done; infer_instance

def prior (x : Tx) (a : Input) (s : S) (t : Nat) : Prop :=
  ∀ u ∈ List.range t, Input.warp u = Input.warp t → x.done a s u
instance (x : Tx) (a : Input) (s t) : Decidable (x.prior a s t) := by
  unfold prior; infer_instance

def joined (x : Tx) (a : Input) (s : S) : Bool :=
  decide (∀ t ∈ List.range (a.count s), x.done a s t)

def permit (x : Tx) (a : Input) (s : S) (d : D) (i : Nat) : Prop :=
  ∃ t ∈ a.tokens d s, x.packed t = true ∧ a.ticket d s t = i

structure Sound (x : Tx) (a : Input) (s : S) (head : D → Nat) : Prop where
  cache : ∀ d w, x.cache d w ≤ head d
  admitted : ∀ t, x.packed t = true → t < a.count s ∧ x.prior a s t ∧
    ∀ d, t ∈ a.tokens d s → a.ticket d s t < head d + 4
  lane : ∀ d, (x.lane d).Sound (x.permit a s d)

structure Grows (x y : Tx) : Prop where
  packed : ∀ t, x.packed t = true → y.packed t = true
  lane : ∀ d, (x.lane d).Grows (y.lane d)

variable {a : Input} {s : S} {head next : D → Nat} {x y : Tx}

theorem Grows.refl (x : Tx) : x.Grows x := ⟨fun _ => id,fun _ => Lane.Grows.refl _⟩

theorem Grows.done (m : x.Grows y) {t} (h : x.done a s t) : y.done a s t :=
  ⟨m.packed t h.1,fun d hit => (m.lane d).marked _ (h.2 d hit)⟩

theorem Grows.prior (m : x.Grows y) {t} (h : x.prior a s t) : y.prior a s t :=
  fun u lt same => m.done (h u lt same)

theorem Grows.joined (m : x.Grows y) (h : x.joined a s = true) : y.joined a s = true :=
  decide_eq_true fun t lt => m.done (of_decide_eq_true h t lt)

theorem Grows.permit (m : x.Grows y) {d i} (h : x.permit a s d i) : y.permit a s d i := by
  obtain ⟨t,hit,pk,pos⟩ := h
  exact ⟨t,hit,m.packed _ pk,pos⟩

theorem Sound.initial (a : Input) (s : S) (head : D → Nat) : ({} : Tx).Sound a s head :=
  ⟨fun _ _ => Nat.zero_le _,by simp,fun _ => Lane.initial _⟩

theorem Sound.grant (v : x.Sound a s head) (le : ∀ d, head d ≤ next d) :
    x.Sound a s next := by
  refine ⟨fun d w => Nat.le_trans (v.cache d w) (le d),?_,v.lane⟩
  intro t packed
  obtain ⟨valid,prior,room⟩ := v.admitted t packed
  exact ⟨valid,prior,fun d hit => Nat.lt_of_lt_of_le (room d hit) (Nat.add_le_add_right (le d) 4)⟩

theorem Sound.room (v : x.Sound a s head) (d i) (permitted : x.permit a s d i) :
    i < head d + 4 := by
  obtain ⟨t,hit,packed,rfl⟩ := permitted
  exact (v.admitted _ packed).2.2 d hit

theorem Sound.reserved (v : x.Sound a s head) (d) : (x.lane d).board.ready ≤ head d + 4 :=
  (v.lane d).bound _ (v.room d)

theorem Sound.bound (v : x.Sound a s head) (d) : (x.lane d).board.ready ≤ a.total d s := by
  apply (v.lane d).bound
  rintro i ⟨t,hit,_,rfl⟩
  exact a.ticket_lt hit

theorem Sound.complete (v : x.Sound a s head) (all : x.joined a s = true) (d) :
    (x.lane d).board.ready = a.total d s := by
  apply Nat.le_antisymm (v.bound d)
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨t,hit,h⟩ := a.atTicket short
  have done := of_decide_eq_true all t (List.mem_range.mpr ((a.mem d s t).mp hit).1)
  have seen := done.2 d hit
  rw [h] at seen
  exact (v.lane d).firstHole seen

/-- Only a participating lane whose cached credit is insufficient polls. -/
def sample (x : Tx) (a : Input) (s : S) (head : D → Nat) (t : Nat) (obs : D → Nat) (d : D) :=
  let old := x.cache d (Input.warp t)
  if t ∈ a.tokens d s ∧ old + 4 ≤ a.ticket d s t then min (obs d) (head d) else old

def fits (a : Input) (s : S) (t : Nat) (value : D → Nat) :=
  ∀ d, t ∈ a.tokens d s → a.ticket d s t < value d + 4
instance (a : Input) (s t value) : Decidable (fits a s t value) := by
  unfold fits; infer_instance

def reserve (x : Tx) (a : Input) (s : S) (t : Nat) (value : D → Nat) : Tx :=
  { x with
    cache := fun d w => if w = Input.warp t then value d else x.cache d w
    packed := fun u => if u = t then decide (fits a s t value) else x.packed u }

def attempt (x : Tx) (a : Input) (s : S) (head : D → Nat) : TxOp → Tx
  | .rest => x
  | .start t obs =>
      if t < a.count s ∧ x.packed t = false ∧ x.prior a s t then
        x.reserve a s t (x.sample a s head t obs)
      else x
  | .mark t d =>
      if t ∈ a.tokens d s ∧ x.packed t = true then
        { x with lane := fun e => if e = d then (x.lane d).mark (a.ticket d s t) else x.lane e }
      else x

theorem Sound.reserve (v : x.Sound a s head) {t obs}
    (valid : t < a.count s) (fresh : x.packed t = false) (prior : x.prior a s t) :
    (x.reserve a s t (x.sample a s head t obs)).Sound a s head ∧
    x.Grows (x.reserve a s t (x.sample a s head t obs)) := by
  let value := x.sample a s head t obs
  have le (d) : value d ≤ head d := by
    unfold value sample
    dsimp only
    split
    · exact Nat.min_le_right _ _
    · exact v.cache _ _
  have grows : x.Grows (x.reserve a s t value) := by
    refine ⟨?_,fun _ => Lane.Grows.refl _⟩
    intro u before
    have ne : u ≠ t := fun eq => Bool.false_ne_true (fresh.symm.trans (eq ▸ before))
    simp [Tx.reserve,ne,before]
  refine ⟨⟨?_,?_,fun d => (v.lane d).widen (fun _ h => grows.permit h)⟩,grows⟩
  · intro d w
    change (if w = Input.warp t then value d else x.cache d w) ≤ head d
    split
    · exact le d
    · exact v.cache d w
  · intro u packed
    change (if u = t then decide (fits a s t value) else x.packed u) = true at packed
    split at packed
    · subst u
      have grant := of_decide_eq_true packed
      exact ⟨valid,grows.prior prior,fun d hit =>
        Nat.lt_of_lt_of_le (grant d hit) (Nat.add_le_add_right (le d) 4)⟩
    · obtain ⟨size,old,room⟩ := v.admitted u packed
      exact ⟨size,grows.prior old,room⟩

theorem Sound.step (v : x.Sound a s head) (credit : ∀ d, head d ≤ (x.lane d).board.ready)
    (op : TxOp) :
    (x.attempt a s head op).Sound a s head ∧ x.Grows (x.attempt a s head op) := by
  cases op with
  | rest => exact ⟨v,Grows.refl x⟩
  | start t obs =>
    simp only [attempt]
    split
    · rename_i h
      exact v.reserve h.1 h.2.1 h.2.2
    · exact ⟨v,Grows.refl x⟩
  | mark t d =>
    simp only [attempt]
    split
    · rename_i allow
      have permitted : x.permit a s d (a.ticket d s t) := ⟨t,allow.1,allow.2,rfl⟩
      obtain ⟨lane,g⟩ := (v.lane d).step (credit d) (v.room d) permitted
      let y : Tx := { x with lane := fun e =>
        if e = d then (x.lane d).mark (a.ticket d s t) else x.lane e }
      have grows : x.Grows y := by
        refine ⟨fun _ => id,?_⟩
        intro e
        by_cases eq : e = d
        · subst e; simpa [y] using g
        · simpa [y,eq] using Lane.Grows.refl (x.lane e)
      refine ⟨⟨v.cache,?_,?_⟩,grows⟩
      · intro u done
        obtain ⟨size,old,room⟩ := v.admitted u done
        exact ⟨size,grows.prior old,room⟩
      · intro e
        change (y.lane e).Sound (x.permit a s e)
        by_cases eq : e = d
        · subst e; simpa [y] using lane
        · simpa [y,eq] using v.lane e
    · exact ⟨v,Grows.refl x⟩

#assert_proof_axioms Sound.step
#assert_proof_axioms Sound.complete
end Tx
end Q1.Progress
