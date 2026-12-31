import CommVerify.Transition
import CommVerify.ProofAudit

/-! Contract for one four-slot ring, sampled at batch boundaries.
A producer can act on stale returned credit. A consumer may observe
any published prefix. We deliberately overapproximate those samples
by intervals. Progress below concerns the queue guards only. -/
namespace N9.Batching
open CommVerify

structure Policy where
  total : Nat
  threshold : Nat
  skipEmpty : Bool
  deriving DecidableEq, Repr

def Policy.valid (p : Policy) : Prop :=
  1 ≤ p.threshold ∧ p.threshold ≤ 3

def Policy.notify (p : Policy) (last n : Nat) : Bool :=
  decide (p.threshold ≤ n-last ∨ n = p.total)

def Policy.signal (p : Policy) (base n : Nat) : Bool :=
  !p.skipEmpty || base != n

structure Ring where
  tail : Nat
  done : Nat
  head : Nat
  credits : Nat
  announcements : Nat
  deriving DecidableEq, Repr

def empty : Ring := ⟨0,0,0,0,0⟩

def push (p : Policy) (s : Ring) (count : Nat) : Ring :=
  {s with tail := s.tail + count,
          announcements := s.announcements + (p.signal s.tail (s.tail+count)).toNat}

def pull (p : Policy) (s : Ring) (n : Nat) : Ring :=
  if p.notify s.head n then {s with done := n, head := n, credits := s.credits+1}
  else {s with done := n}

inductive Step (p : Policy) : Ring → Ring → Prop
  | send {s h n} (sample : h ≤ s.head) (room : s.tail+2 ≤ 4+h)
      (size : n ≤ 2) (left : s.tail+n ≤ p.total) : Step p s (push p s n)
  | receive {s n} (advance : s.done < n) (available : n ≤ s.tail) :
      Step p s (pull p s n)

structure Sound (p : Policy) (s : Ring) : Prop where
  returned : s.head ≤ s.done
  observed : s.done ≤ s.tail
  sent : s.tail ≤ p.total
  capacity : s.tail ≤ s.head+4
  lag : s.done < s.head+p.threshold
  flush : s.done = p.total → s.head = p.total
  cost : s.credits * p.threshold ≤ s.head + (if s.head = p.total then p.threshold-1 else 0)
  signals : p.skipEmpty = true → s.announcements ≤ s.tail

variable {p : Policy} {s v : Ring}

theorem positiveSignal {a b : Nat} (h : a < b) : p.signal a b = true := by
  simp [Policy.signal, Nat.ne_of_lt h]

theorem preserves (h : p.valid) (e : Step p s v) (i : Sound p s) : Sound p v := by
  obtain ⟨pos,bound⟩ := h
  obtain ⟨a,b,c,d,lag,flush,cost,signals⟩ := i
  cases e with
  | @send head n sample room size left =>
    refine ⟨a,?_,left,?_,lag,flush,cost,?_⟩
    · change s.done ≤ s.tail+n; omega
    · change s.tail+n ≤ s.head+4; omega
    intro skip
    have old := signals skip
    by_cases zero : n = 0
    · simp [push,Policy.signal,skip,zero,old]
    · simp [push,positiveSignal (show s.tail < s.tail+n by omega)] <;> omega
  | @receive n advance available =>
    have earlier : s.head ≠ p.total := by omega
    simp only [earlier, ite_false, Nat.add_zero] at cost
    unfold pull
    split
    · rename_i release
      simp only [Policy.notify,decide_eq_true_eq] at release
      refine ⟨Nat.le_refl _,available,c,?_,?_,fun eq => eq,?_,signals⟩
      · change s.tail ≤ n+4; omega
      · change n < n+p.threshold; omega
      · change (s.credits+1)*p.threshold ≤ n + (if n = p.total then p.threshold-1 else 0)
        rw [Nat.succ_mul]
        split <;> omega
    · rename_i delay
      simp only [Policy.notify,decide_eq_true_eq] at delay
      refine ⟨by change s.head ≤ n; omega, available,c,d,?_,?_,?_,signals⟩
      · change n < s.head+p.threshold; omega
      · change n = p.total → s.head = p.total; omega
      · simp [earlier,cost]

theorem reachable (valid : p.valid) (r : Reachable (Step p) empty s) : Sound p s := by
  apply r.invariant (inv := Sound p) _ (fun step h => preserves valid step h)
  have pos := valid.1
  constructor <;> simp [empty] <;> omega

/-- At a quiescent guard cut, either terminal, a positive receive
is available, or a fresh head grants even a two-slot reservation. -/
theorem noCreditStall (valid : p.valid) (r : Reachable (Step p) empty s) :
    s.done = p.total ∨ s.done < s.tail ∨ s.tail+2 ≤ 4+s.head := by
  have i := reachable valid r
  have obs := i.observed
  have lag := i.lag
  have bound := valid.2
  omega

theorem reclaimed (valid : p.valid) (r : Reachable (Step p) empty s)
    (last : s.done = p.total) :
    s.head = p.total ∧ s.credits*p.threshold ≤ p.total+p.threshold-1 := by
  have i := reachable valid r
  have finished := i.flush last
  have cost := i.cost
  rw [finished,ite_eq_left rfl] at cost
  have := valid.1
  exact ⟨finished,by omega⟩

theorem dropsOnlyEmpty (skip : p.skipEmpty = true) (n : Nat) :
    p.signal s.tail (s.tail+n) = false ↔ n = 0 := by
  simp [Policy.signal,skip]

-- Counterexample to using the entire capacity as a fixed threshold.
def tooLate : Policy := ⟨12,4,true⟩
def stuck : Ring := ⟨3,3,0,0,2⟩

theorem thresholdFour :
    Reachable (Step tooLate) empty stuck ∧ stuck.done < tooLate.total ∧
    stuck.done = stuck.tail ∧ ¬ (stuck.tail+2 ≤ 4+stuck.head) := by
  have first : Reachable (Step tooLate) empty (push tooLate empty 2) :=
    .step .initial (.send (h:=0) (n:=2) (by decide) (by decide) (by decide) (by decide))
  have second : Reachable (Step tooLate) empty (push tooLate (push tooLate empty 2) 1) :=
    .step first (.send (h:=0) (n:=1) (by decide) (by decide)
      (by decide) (by decide))
  exact ⟨.step second (.receive (n:=3) (by decide) (by decide)),
    by decide, rfl, by decide⟩

#assert_proof_axioms reachable
#assert_proof_axioms noCreditStall
#assert_proof_axioms reclaimed
#assert_proof_axioms dropsOnlyEmpty
#assert_proof_axioms thresholdFour
end N9.Batching
