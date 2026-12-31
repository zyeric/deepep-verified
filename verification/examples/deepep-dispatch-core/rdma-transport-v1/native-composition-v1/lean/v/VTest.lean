import VPlan
import AHResume

/-! A computable prefix test. No future execution, scheduler or F2 path
appears in the test. The cold run assumption is used only in the proofs. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane)
open Extra.Fifo (applied report)
variable {a : Input} {u v : Run a} {m : Mode} {d c : D} {n i : Nat}

theorem aligned_iff (b : Scanner) : Aligned b ↔ Compatible b := by
  constructor
  · intro h s empty skipped l
    exact (blank_iff _ _).mp (h s ((blank_iff _ _).mpr ⟨empty,skipped⟩) l)
  · intro h s miss l
    obtain ⟨no,yes⟩ := (blank_iff _ _).mp miss
    exact (blank_iff _ _).mpr (h s no yes l)

theorem stopped (init : u.state 0 = World.initial a) (d : D) (n : Nat) :
    (board u d n).exited = true → Aligned (board u d n) := by
  induction n with
  | zero => simp [board,init,World.initial]
  | succ i ih =>
    by_cases site : u.site i = .scan d
    · unfold board
      rw [scanAt site]
      exact stoppedStep (possible u d init i) ih _ _
    · unfold board
      rw [scanStable site]
      exact ih

/-- Unbounded notation in Request reduces to a bounded choice because
waiting at the actual start site entails t < count. -/
def requestAt (u : Run a) (d : D) (s : S) (w : W) (i : Nat) :=
  ∃ t : Fin (a.count s), u.site i = .start s t.val ∧ Input.warp t.val = w ∧
    (u.state i).waiting a (.start s t.val) ∧ t.val ∈ a.tokens d s ∧
    observed u d s w i + 4 ≤ a.ticket d s t.val

instance (u : Run a) (d s w i) : Decidable (requestAt u d s w i) := by
  unfold requestAt
  simp only [World.waiting]
  infer_instance

theorem request_iff (u : Run a) (d s w i) : requestAt u d s w i ↔ Request u d s w i := by
  constructor
  · rintro ⟨t,h⟩; exact ⟨t.val,h⟩
  · rintro ⟨t,h,g,waiting,more⟩
    exact ⟨⟨t,waiting.1⟩,h,g,waiting,more⟩

def CheckStep (u : Run a) (d : D) (i : Nat) :=
  (∀ s : S, ∀ w : W, requestAt u d s w i →
    ∃ j : Fin (i+1), applied u d s j.val = u.values i (.credit d s) (activeLane d)) ∧
  (∀ s : S, ∀ r : R, (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) →
    ∃ j : Fin (i+1), report u d s r j.val = raw u d s r i) ∧
  (u.site i = .scan d → (board u d i).exited = false → (board u d i).cursor = 8 →
    Votes (board u d i))

instance (u : Run a) (d i) : Decidable (CheckStep u d i) := by
  unfold CheckStep Votes
  infer_instance

theorem checkStep_iff (u : Run a) (d i) : CheckStep u d i ↔ ReadAt u d i := by
  constructor
  · rintro ⟨credit,scan,close⟩
    refine ⟨?_,?_,close⟩
    · intro s w req
      obtain ⟨j,h⟩ := credit s w ((request_iff _ _ _ _ _).mpr req)
      exact ⟨j.val,Nat.le_of_lt_succ j.isLt,h⟩
    · intro s r ask
      obtain ⟨j,h⟩ := scan s r ask
      exact ⟨j.val,Nat.le_of_lt_succ j.isLt,h⟩
  · intro h
    refine ⟨?_,?_,h.exit⟩
    · intro s w req
      obtain ⟨j,le,eq⟩ := h.credit s w ((request_iff _ _ _ _ _).mp req)
      exact ⟨⟨j,Nat.lt_succ_of_le le⟩,eq⟩
    · intro s r ask
      obtain ⟨j,le,eq⟩ := h.scan s r ask
      exact ⟨⟨j,Nat.lt_succ_of_le le⟩,eq⟩

def CheckPrefix (u : Run a) (d : D) (n : Nat) := ∀ i : Fin n, CheckStep u d i.val

instance (u : Run a) (d n) : Decidable (CheckPrefix u d n) := by
  unfold CheckPrefix
  infer_instance

theorem checkPrefix_iff (u : Run a) (d n) : CheckPrefix u d n ↔ Reads u d n :=
  ⟨fun h i hi => (checkStep_iff _ _ _).mp (h ⟨i,hi⟩),
   fun h j => (checkStep_iff _ _ _).mpr (h j.val j.isLt)⟩

/-- No c dependence. The test is uniform in the F2 channel tag. -/
def Viable (m : Mode) (u : Run a) (d : D) (n : Nat) :=
  Reads u d n ∧ Prepared m (u.state n) d

instance (m) (u : Run a) (d n) : Decidable (Viable m u d n) :=
  decidable_of_iff (CheckPrefix u d n ∧ Prepared m (u.state n) d)
    (and_congr_left' (checkPrefix_iff u d n))

theorem replay_iff (init : u.state 0 = World.initial a) (m c d n) :
    Viable m u d n ↔ Exact u c d n ∧ Prepared m (u.state n) d := by
  unfold Viable Exact
  rw [iffReads u init c d n]

theorem sameTest (init : u.state 0 = World.initial a) (same : Same u v n) (m d) :
    Viable m u d n ↔ Viable m v d n := by
  unfold Viable
  rw [same.state (Nat.le_refl _)]
  exact and_congr_left' ⟨same.reads init,same.symm.reads (same.1.symm.trans init)⟩

/-- Executable interface on an actual finite list, padded only by idle. -/
def check (m : Mode) (a : Input) (d : D) (p : List Attempt) : Bool :=
  decide (Viable m (follow a p) d p.length)

theorem check_iff (init : u.state 0 = World.initial a) (m d n) :
    check m a d (Tape u n) = true ↔ Viable m u d n := by
  have len : (Tape u n).length = n := by simp [Tape]
  have eq := preserved a (Tape u n)
  rw [len] at eq
  unfold check
  rw [len,decide_eq_true_eq]
  exact sameTest (u := follow a (Tape u n)) rfl (sameTape init.symm eq) m d

/-- Four observable bits suffice to classify the residual decision. -/
structure Summary where
  replay : Bool
  aligned : Bool
  freshSlot : Bool
  oldSlot : Bool
  deriving DecidableEq, Repr

def summary (u : Run a) (d : D) (n : Nat) : Summary :=
  let b := board u d n
  let p := (u.state n).ports d
  ⟨decide (CheckPrefix u d n),decide (Aligned b),decide (Window .fresh b p),
    decide (Window .history b p)⟩

def Summary.accept (s : Summary) (m : Mode) :=
  s.replay && (s.aligned || if m = .fresh then s.freshSlot else s.oldSlot)

theorem summary_iff (m) (u : Run a) (d n) :
    (summary u d n).accept m = true ↔ Viable m u d n := by
  cases m <;> simp [Summary.accept,summary,Viable,Prepared,Good,checkPrefix_iff,board]

#assert_proof_axioms aligned_iff
#assert_proof_axioms check_iff
#assert_proof_axioms summary_iff
#assert_proof_axioms replay_iff
end Q1.Progress.Viability
