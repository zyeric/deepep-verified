import SameHistory

/-! Additional, locally checkable conditions for exact replay in the
stricter F2 semantics. They constrain only actual loads and closes at
this destination in the given prefix. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

variable {a : Input} (u : Run a) (d : D) {i n : Nat}

structure ReadAt (i : Nat) : Prop where
  credit : ∀ s w, Request u d s w i →
    ∃ j, j ≤ i ∧ applied u d s j = u.values i (.credit d s) (activeLane d)
  scan : ∀ s r, (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) →
    ∃ j, j ≤ i ∧ report u d s r j = raw u d s r i
  exit : u.site i = .scan d → (board u d i).exited = false → (board u d i).cursor = 8 →
    ∀ s, (board u d i).sample (activeLane s) = none → (board u d i).empty = true

def Reads (n : Nat) := ∀ i, i < n → ReadAt u d i

def PossibleFlags (b : Scanner) := ∀ f, b.flags = some f → b.cursor < 8

theorem possibleStep {b : Scanner} (h : PossibleFlags b) (p o) : PossibleFlags (b.tick p o) := by
  simp only [Scanner.tick]
  split
  · exact h
  split
  · rename_i lt
    cases b.flags with
    | none => exact fun _ _ => lt
    | some f => simp [PossibleFlags,Scanner.visit]
  · unfold Scanner.finish
    split
    · exact h
    · simp [PossibleFlags]

theorem possible (init : u.state 0 = World.initial a) (n : Nat) :
    PossibleFlags (board u d n) := by
  induction n with
  | zero => simp [PossibleFlags,board,init,World.initial]
  | succ i ih =>
    by_cases site : u.site i = .scan d
    · unfold board; rw [Extra.scanStep d i site]; exact possibleStep ih _ _
    · unfold board; rw [Extra.scanFrame d i site]; exact ih

/-- All lanes agree on whether a head was sampled. They need not
agree on the amounts (different sources have different reports). -/
structure Together (b : Scanner) : Prop where
  samples : ∀ l k, b.sample l = none → b.sample k = none
  flags : ∀ f, b.flags = some f → ∀ l k, f l = f k

theorem togetherStep {b : Scanner} (h : Together b) (p : Ports) (o : ScanRead)
    (agree : ∀ l k r, o.flag l r = o.flag k r) : Together (b.tick p o) := by
  simp only [Scanner.tick]
  split
  · exact h
  split
  · cases held : b.flags with
    | none =>
      refine ⟨h.samples,?_⟩
      intro f e l k
      obtain rfl := Option.some.inj e
      simp only [agree l k]
    | some f =>
      refine ⟨?_,by simp [Scanner.visit]⟩
      intro l k eq
      have same := h.flags f held l k
      simp only [Scanner.visit,same] at eq ⊢
      split at eq
      · rename_i yes; rw [ite_eq_left yes]; exact h.samples l k eq
      · contradiction
  · unfold Scanner.finish
    split
    · exact ⟨h.samples,h.flags⟩
    · exact ⟨fun _ _ _ => rfl,by simp⟩

theorem together (init : u.state 0 = World.initial a)
    (agree : ∀ i, i < n → u.site i = .scan d → ∀ l k r,
      (scanRead (u.values i) d).flag l r = (scanRead (u.values i) d).flag k r) :
    Together (board u d n) := by
  induction n with
  | zero => unfold board; rw [init]; exact ⟨fun _ _ _ => rfl,by simp [World.initial]⟩
  | succ n ih =>
    have h := ih (fun i lt => agree i (by omega))
    unfold board
    by_cases site : u.site n = .scan d
    · rw [Extra.scanStep d n site]
      exact togetherStep h _ _ (agree n (Nat.lt_succ_self _) site)
    · rw [Extra.scanFrame d n site]; exact h

theorem latest (init : u.state 0 = World.initial a)
    (now : ∀ i, i < n → u.values i = current (u.cut i)) : Reads u d n := by
  intro i hi
  constructor
  · intro s w _
    refine ⟨i,Nat.le_refl i,?_⟩
    rw [now i hi]; rfl
  · intro s r _
    refine ⟨i,Nat.le_refl i,?_⟩
    rw [raw,now i hi]
    exact (Nat.min_self _).symm
  · intro _ _ _ s clear
    have h := together (n := i) u d init (by
      intro j lt _ l k r
      rw [now j (by omega)]; rfl)
    exact (Scanner.empty_iff _).mpr (fun l => h.samples _ l clear)

theorem roundReads (a : Input) (d : D) (n : Nat) :
    Reads (roundRun (show World.Reach a (World.initial a) from .initial)) d n :=
  latest _ d rfl (fun _ _ => World.latestValues _ _ _)

theorem pairReads (l : Launch) (c d : D) (n : Nat) :
    Reads ((Pair.client l).channel c) d n := by
  apply latest _ d rfl
  intro i _
  change ((Pair.client l).state i c).values (l.slice c) ((Pair.choose l i).atChannel c) = _
  unfold Run.cut Pair.Trace.channel
  simp only [Choice.atChannel]
  split <;> simp only [Pair.choose,fresh,World.latestValues] <;> rfl

#assert_proof_axioms possible
#assert_proof_axioms latest
#assert_proof_axioms roundReads
#assert_proof_axioms pairReads
end Q1.Progress.CreditBridge.Lift
