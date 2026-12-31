import LWFull

/-! Stopping at the first conclusive verdict is safe. Inspect before
consuming the next raw choice, including at cut zero and the fuel limit.
All decisions use the existing AllWords cursor. No finite timeout is a
failure certificate unless a particular first bad tick was observed. -/
namespace Q1.Progress.Output.Dispatch.Late.Online
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening.Monitor.AllWords (Cursor initialCursor step atTime snoc_run)
open Timeout (Verdict inspect status)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

variable {B : Launch} (v : Pair.Trace B)

def loop (x : Cursor B) (i : Nat) : Nat → Nat × Verdict
  | 0 => (i,inspect x)
  | n+1 => if inspect x = .pending then loop (step x (v.offer i)) (i+1) n
           else (i,inspect x)

def scan (fuel : Nat) := loop v (initialCursor B) 0 fuel

structure Stopped (i fuel : Nat) (p : Nat × Verdict) : Prop where
  bound : i ≤ p.1 ∧ p.1 ≤ i+fuel
  atStop : status v p.1 = p.2
  earlier : ∀ j, i ≤ j → j < p.1 → status v j = .pending
  limit : p.2 = .pending → p.1 = i+fuel

theorem advance (i : Nat) : atTime v (i+1) = step (atTime v i) (v.offer i) := by
  rw [atTime,Native.tape_succ,snoc_run]
  rfl

theorem correct (i fuel : Nat) : Stopped v i fuel (loop v (atTime v i) i fuel) := by
  induction fuel generalizing i with
  | zero =>
    rw [loop]
    exact ⟨⟨Nat.le_refl _,Nat.le_refl _⟩,rfl,fun _ le lt =>
      False.elim (Nat.not_lt_of_ge le lt),fun _ => rfl⟩
  | succ n ih =>
    rw [loop]
    split
    next h =>
      rw [← advance]
      have s := ih (i+1)
      obtain ⟨lo,hi⟩ := s.bound
      refine ⟨⟨by omega,by omega⟩,s.atStop,?_,?_⟩
      · intro j le lt
        rcases Nat.eq_or_lt_of_le le with eq | before
        · subst j
          exact h
        exact s.earlier j before lt
      · intro pend
        exact (s.limit pend).trans (by omega)
    next h =>
      exact ⟨⟨Nat.le_refl _,Nat.le_add_right _ _⟩,rfl,
        fun _ le lt => False.elim (Nat.not_lt_of_ge le lt),
        fun pending => False.elim (h pending)⟩

theorem position (fuel : Nat) : Stopped v 0 fuel (scan v fuel) :=
  correct v 0 fuel

variable {v} (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

structure Decision (v : Pair.Trace B) (fuel : Nat) (p : Nat × Verdict) : Prop where
  observed : Stopped v 0 fuel p
  success : p.2 = .accepted ↔ First v p.1 ∧ Certified u fit v p.1 ∧ CompleteRun u fit v
  failure : ∀ i, p.2 = .rejected i ↔ p.1 = i+1 ∧ Fault v i ∧
    Q1.Progress.Evening.Provider v i ∧ ∀ w, Viability.PairedSame v w p.1 → ¬ CompleteRun u fit w
  pending : p.2 = .pending ↔ p.1 = fuel ∧
    (∃ w, Viability.PairedSame v w fuel ∧ CompleteRun u fit w) ∧
    ∃ z, Viability.PairedSame v z fuel ∧ ¬ CompleteRun u fit z

theorem decideAt (cold : v.state 0 = Pair.initial B) (fuel : Nat) :
    Decision u fit v fuel (scan v fuel) := by
  have watch := monitor u fit cold
  have s := position v fuel
  generalize eq : scan v fuel = p at s ⊢
  refine ⟨s,?_,?_,?_⟩
  · rw [← s.atStop]
    constructor
    · intro accepted
      have complete := (watch.accepted p.1).mp accepted v ⟨rfl,fun _ _ => rfl⟩
      refine ⟨⟨((Timeout.accept cold p.1).mp accepted).2,?_⟩,
        (watch.certified p.1).mp accepted,complete⟩
      intro i fin
      apply Nat.le_of_not_lt
      intro lt
      exact ((Timeout.pending cold i).mp (s.earlier i (Nat.zero_le _) lt)).2 fin
    exact fun h => (watch.certified p.1).mpr h.2.1
  · intro i
    rw [← s.atStop]
    constructor
    · intro fault
      obtain ⟨lt,pre,why⟩ := (Timeout.reject cold p.1 i).mp fault
      have exactCut : p.1 = i+1 := by
        apply Nat.le_antisymm _ lt
        apply Nat.le_of_not_lt
        intro further
        have wait := s.earlier (i+1) (Nat.zero_le _) further
        have prev := ((Timeout.pending cold _).mp wait).1
        exact ((prefixLegal_iff cold _).mpr prev i (Nat.lt_succ_self _)) why
      exact ⟨exactCut,why,pre,(watch.rejected p.1).mp ⟨i,fault⟩⟩
    exact fun h => (Timeout.reject cold p.1 i).mpr ⟨by rw [h.1]; exact Nat.lt_succ_self _,
      h.2.2.1,h.2.1⟩
  · constructor
    · intro wait
      have atEnd : p.1 = fuel := (s.limit wait).trans (Nat.zero_add _)
      refine ⟨atEnd,(watch.pending fuel).mp ?_⟩
      rw [← atEnd,s.atStop,wait]
    rintro ⟨last,pos,neg⟩
    rw [← s.atStop,last]
    exact (watch.pending fuel).mpr ⟨pos,neg⟩

theorem verified (size : Within B) :
    DispatchContract u size.fits ∧
    (∀ v : Pair.Trace B, v.state 0 = Pair.initial B →
      Monitored u size.fits v ∧ ∀ n, Decision u size.fits v n (scan v n)) ∧
    ∀ f : Nat → Choice, StreamResult u size.fits f ∧
      ∀ n, Decision u size.fits (play B f) n (scan (play B f) n) := by
  obtain ⟨contract,history,raw⟩ := full u size
  exact ⟨contract,fun _ init => ⟨history _ init,decideAt u size.fits init⟩,
    fun f => ⟨(raw f).1,decideAt u size.fits rfl⟩⟩

#assert_proof_axioms advance
#assert_proof_axioms correct
#assert_proof_axioms position
#assert_proof_axioms decideAt
#assert_proof_axioms verified
#print axioms decideAt
#print axioms verified
end Q1.Progress.Output.Dispatch.Late.Online
