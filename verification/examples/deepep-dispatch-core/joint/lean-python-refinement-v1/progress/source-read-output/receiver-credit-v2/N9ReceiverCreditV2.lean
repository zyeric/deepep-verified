import N9FourCredit

namespace N9.ReceiverCreditV2

/-- One occurrence per participating lane. The metadata read covers all
    eight bytes, including the word not used by the nonzero lanes. -/
inductive Reader
  | metadata (lane : Fin 32)
  | inbound
  | index (lane : Fin 4)
  | weight (lane : Fin 4)
  deriving DecidableEq

def Reader.lane : Reader → Fin 32
  | .metadata k => k
  | .inbound => 0
  | .index k | .weight k => ⟨k.val, by omega⟩

/-- Local coordinates for one invocation, one queue. A returned value n
    names the head store, not ticket n. A poll identity p can supply more
    than one cached room test. Only the issued prefix is constrained. -/
structure Timeline where
  limit : Nat
  returned : Nat → Prop
  done : Nat → Reader → Nat
  operand : Nat → Reader → Nat
  tx : Nat → Nat
  phase : Nat → Nat
  waited : Nat → Nat
  arrive : Nat → Fin 32 → Nat
  joined : Nat → Nat
  request : Nat → Nat
  source : Nat → Fin 4 → Nat
  pollDone : Nat → Nat
  broadcast : Nat → Nat
  selected : Nat → Option Nat
  compareAt : Nat → Nat
  entered : Nat → Nat
  base : Nat → Nat
  issue : Nat → Nat

def Timeline.covered (t : Timeline) (q : Nat) := ∃ n, t.returned n ∧ q < n

/-- Little-endian assembly. Each byte may have a different origin, even
    though single-copy atomicity can be stronger for the actual head. -/
def word (w : Fin 4 → Nat) :=
  w 0 % 256 + (w 1 / 256 % 256) * 256 +
  (w 2 / 65536 % 256) * 65536 + (w 3 / 16777216 % 256) * 16777216

def Timeline.cached (t : Timeline) (b : Nat) :=
  match t.selected b with
  | none => 0
  | some p => word (t.source p)

/-- Conditional local lowering of the register and mbarrier dependencies.
    A full scalar result must have arrived by its operand consumption,
    or by the lane's arrival if the unused part is drained there. -/
structure LocalReceiver (t : Timeline) : Prop where
  legal : ∀ n, t.returned n → 0 < n ∧ n ≤ t.limit
  registers : ∀ q, t.covered q → ∀ r, r ≠ Reader.inbound →
    t.done q r ≤ t.operand q r ∧ t.operand q r ≤ t.arrive q r.lane
  capture : ∀ q, t.covered q → t.done q .inbound ≤ t.tx q
  success : ∀ q, t.covered q →
    t.phase q ≤ q ∧ q ≤ t.phase q + 1 ∧ t.phase q % 2 = q % 2 ∧
    t.tx (t.phase q) ≤ t.waited q ∧ t.waited q ≤ t.arrive q 0
  loop : ∀ q, t.covered (q+1) → t.joined q ≤ t.arrive (q+1) 0
  commit : ∀ n, t.returned n → t.joined (n-1) < t.request n

structure Receiver (t : Timeline) : Prop extends LocalReceiver t where
  warp : ∀ q, t.covered q → ∀ lane, t.arrive q lane ≤ t.joined q

/-- The selected poll is the one whose lane-zero result reaches this
    room test. No requirement that this be the most recent global store.
    Request-before-observation is needed only for low-byte RF. -/
structure Poll (t : Timeline) (b p : Nat) : Prop where
  writers : ∀ i, t.source p i = 0 ∨ t.returned (t.source p i)
  lowRF : t.source p 0 ≠ 0 → t.request (t.source p 0) ≤ t.pollDone p
  shuffle : t.pollDone p ≤ t.broadcast p
  compare : t.broadcast p ≤ t.compareAt b

structure Issuer (t : Timeline) : Prop where
  member : ∀ q, q < t.limit → t.base q ≤ q ∧ q < t.base q + 2
  sampled : ∀ q, q < t.limit → ∀ p, t.selected (t.base q) = some p → Poll t (t.base q) p
  space : ∀ q, q < t.limit → 4 - (t.base q : Int) + t.cached (t.base q) ≥ 2
  branch : ∀ q, q < t.limit → t.compareAt (t.base q) ≤ t.entered (t.base q)
  launch : ∀ q, q < t.limit → t.entered (t.base q) < t.issue q

structure Realization (t : Timeline) : Prop extends Receiver t, Issuer t where
  bound : t.limit ≤ 12

variable {t : Timeline}

theorem low_word {w : Fin 4 → Nat} (bound : ∀ i, w i ≤ 12) : word w = w 0 := by
  have := bound 0
  have := bound 1
  have := bound 2
  have := bound 3
  unfold word
  omega

/-- Separate head-only check, unused in the operational proof.
    Numbering the sources in coherence order and forbidding an older
    byte next to a newer one (single-copy atomicity) implies one origin. -/
theorem same_origin {w : Fin 4 → Nat}
    (singleCopy : ∀ i j, ¬ w i < w j) (i : Fin 4) : w i = w 0 :=
  Nat.le_antisymm (Nat.le_of_not_gt (singleCopy 0 i)) (Nat.le_of_not_gt (singleCopy i 0))

theorem all_joined (h : Receiver t) {q : Nat} (c : t.covered q) (r : Reader) :
    t.done q r ≤ t.joined q := by
  by_cases bulk : r = .inbound
  · subst r
    obtain ⟨lo,hi,parity,waited,arrival⟩ := h.success q c
    have same : t.phase q = q := by omega
    rw [same] at waited
    exact Nat.le_trans (h.capture q c) (Nat.le_trans waited (Nat.le_trans arrival (h.warp q c 0)))
  · obtain ⟨operand,arrival⟩ := h.registers q c r bulk
    exact Nat.le_trans operand (Nat.le_trans arrival (h.warp q c r.lane))

theorem joined_prefix (h : Receiver t) {q k : Nat} (c : t.covered k) (le : q ≤ k) :
    t.joined q ≤ t.joined k := by
  induction k with
  | zero =>
    have : q = 0 := by omega
    exact this ▸ Nat.le_refl _
  | succ k ih =>
    by_cases eq : q = k+1
    · exact eq ▸ Nat.le_refl _
    obtain ⟨n,ret,lt⟩ := c
    exact Nat.le_trans (ih ⟨n,ret,by omega⟩ (by omega))
      (Nat.le_trans (h.loop k ⟨n,ret,lt⟩) (h.warp _ ⟨n,ret,lt⟩ 0))

theorem before_return (h : Receiver t) {q n : Nat}
    (ret : t.returned n) (covers : q < n) (r : Reader) : t.done q r < t.request n := by
  exact Nat.lt_of_le_of_lt (all_joined h ⟨n,ret,covers⟩ r)
    (Nat.lt_of_le_of_lt (joined_prefix h (k := n-1) ⟨n,ret,by omega⟩ (by omega)) (h.commit n ret))

/-- The batch may be short or the new ticket may be its second member.
    The low byte necessarily refers to a positive, covering head store. -/
theorem credit (h : Realization t) {old newer : Nat} (issued : newer < t.limit)
    (wrap : old + 4 ≤ newer) :
    ∃ p, t.selected (t.base newer) = some p ∧
      t.cached (t.base newer) = t.source p 0 ∧ t.returned (t.source p 0) ∧
      old < t.source p 0 ∧ t.request (t.source p 0) ≤ t.pollDone p ∧
      t.pollDone p < t.issue newer := by
  have member := h.member newer issued
  have room := h.space newer issued
  have covers : old < t.cached (t.base newer) := by omega
  cases sel : t.selected (t.base newer) with
  | none =>
    simp [Timeline.cached,sel] at covers
  | some p =>
    have hp := h.sampled newer issued p sel
    have value : t.cached (t.base newer) = t.source p 0 := by
      simp only [Timeline.cached,sel]
      apply low_word
      intro i
      rcases hp.writers i with zero | pos
      · omega
      · exact Nat.le_trans (h.legal _ pos).2 h.bound
    rw [value] at covers
    have positive : t.source p 0 ≠ 0 := by omega
    exact ⟨p,rfl,value,(hp.writers 0).resolve_left positive,covers,hp.lowRF positive,
      Nat.lt_of_le_of_lt (Nat.le_trans hp.shuffle (Nat.le_trans hp.compare (h.branch newer issued)))
        (h.launch newer issued)⟩

theorem retired (h : Realization t) {old newer : Nat} (issued : newer < t.limit)
    (wrap : old + 4 ≤ newer) (reader : Reader) : t.done old reader < t.issue newer := by
  obtain ⟨_,_,_,ret,covers,rf,issuer⟩ := credit h issued wrap
  exact FourCredit.completion_before_reuse (before_return h.toReceiver ret covers reader) rf issuer

theorem no_future (h : Realization t) {old newer : Nat} (issued : newer < t.limit)
    (wrap : old + 4 ≤ newer) (reader : Reader)
    (dataRF : t.issue newer ≤ t.done old reader) : False :=
  Nat.not_le_of_gt (retired h issued wrap reader) dataRF

#assert_proof_axioms low_word
#assert_proof_axioms same_origin
#assert_proof_axioms all_joined
#assert_proof_axioms joined_prefix
#assert_proof_axioms before_return
#assert_proof_axioms credit
#assert_proof_axioms retired
#assert_proof_axioms no_future

end N9.ReceiverCreditV2
