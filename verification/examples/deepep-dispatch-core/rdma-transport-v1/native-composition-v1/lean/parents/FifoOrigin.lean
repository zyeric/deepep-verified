import FifoHistory

namespace Q1.Progress.Extra.Fifo

/-- An increasing endpoint on the receiver side comes from the actual
head of the queue present before this tick. -/
theorem move {x : Wire} (n r : Nat) (op : WireOp) :
    let y := x.attempt n r op
    (x.sent < y.sent → ∃ h, op = .submit h) ∧
    (x.published < y.published → op = .deliver ∧ y.published ∈ x.data) ∧
    (x.applied < y.applied → op = .apply ∧ y.applied ∈ x.grants) := by
  cases op with
  | rest => simp [Wire.attempt]
  | submit h => simp only [Wire.attempt]; split <;> simp
  | deliver => cases hd : x.data <;> simp [Wire.attempt,hd]
  | apply => cases hd : x.grants <;> simp [Wire.attempt,hd]

theorem opSites (k : Site) (read : Values) (d s) :
    (∀ h, k.wire read d s = .submit h → k = .submit d s) ∧
    (k.wire read d s = .deliver → k = .deliver d s) ∧
    (k.wire read d s = .apply → k = .apply d s) := by
  cases k <;> simp [Site.wire]
  all_goals split <;> simp_all

variable {a : Input} (u : Run a) (d : D) (s : S) {i m : Nat}

theorem effects (i : Nat) :
    (submitted u d s i < submitted u d s (i+1) → u.site i = .submit d s) ∧
    (landed u d s i < landed u d s (i+1) →
      u.site i = .deliver d s ∧ landed u d s (i+1) ∈ ((u.state i).wire d s).data) ∧
    (applied u d s i < applied u d s (i+1) →
      u.site i = .apply d s ∧ applied u d s (i+1) ∈ ((u.state i).wire d s).grants) := by
  let k := u.site i
  let op := k.wire (u.values i) d s
  have step := move (x := (u.state i).wire d s) (a.total d s) ((u.state i).ready d s) op
  simp only [submitted,landed,applied,World.tails,World.heads]
  rw [u.next]
  simp only [World.advance,Wire.sent_credit,Wire.pub_credit,Wire.applied_credit]
  refine ⟨?_,?_,?_⟩
  · intro lt
    obtain ⟨h,eq⟩ := step.1 lt
    exact (opSites k (u.values i) d s).1 h eq
  · intro lt
    obtain ⟨eq,mem⟩ := step.2.1 lt
    exact ⟨(opSites k (u.values i) d s).2.1 eq,mem⟩
  · intro lt
    obtain ⟨eq,mem⟩ := step.2.2 lt
    exact ⟨(opSites k (u.values i) d s).2.2 eq,mem⟩

theorem paidByScan (i : Nat) (lt : issued u d s i < issued u d s (i+1)) :
    u.site i = .scan d := by
  apply Classical.byContradiction
  intro other
  simp only [issued,u.next i,World.advance,ite_eq_right other] at lt
  exact (Nat.lt_irrefl _ lt).elim

theorem source (init : u.state 0 = World.initial a) (h : At (landed u d s) i m) :
    u.site i = .deliver d s ∧
      ∃ j, j < i ∧ At (submitted u d s) j m ∧ u.site j = .submit d s ∧
        ∀ k, At (submitted u d s) k m → k = j := by
  obtain ⟨action,queue⟩ := (effects u d s i).2.1 h.1
  rw [h.2] at queue
  have eq := (all u d s i).1
  rw [init] at eq
  change [] ++ _ = _ at eq
  rw [List.nil_append] at eq
  have mem : m ∈ history (submitted u d s) i := by
    rw [eq]; exact List.mem_append_right _ queue
  obtain ⟨j,earlier,point⟩ := (occurrence ..).mp mem
  exact ⟨action,j,earlier,point,(effects u d s j).1 point.1,fun _ next =>
    unique (fun _ _ le => ((u.grows le).link d s).sent) next point⟩

theorem credit (init : u.state 0 = World.initial a) (h : At (applied u d s) i m) :
    u.site i = .apply d s ∧
      ∃ j, j < i ∧ At (issued u d s) j m ∧ u.site j = .scan d ∧
        ∀ k, At (issued u d s) k m → k = j := by
  obtain ⟨action,queue⟩ := (effects u d s i).2.2 h.1
  rw [h.2] at queue
  have eq := (all u d s i).2
  rw [init] at eq
  change [] ++ _ = _ at eq
  rw [List.nil_append] at eq
  have mem : m ∈ history (issued u d s) i := by
    rw [eq]; exact List.mem_append_right _ queue
  obtain ⟨j,earlier,point⟩ := (occurrence ..).mp mem
  exact ⟨action,j,earlier,point,paidByScan u d s j point.1,fun _ next =>
    unique (fun _ _ le => ((u.grows le).link d s).issued) next point⟩

#assert_proof_axioms credit
#assert_proof_axioms source
end Q1.Progress.Extra.Fifo
