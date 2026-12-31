import EAMonitorFullStep
import EAMonitorFullAlarm

/-! One traversal in native choice order. Continue advancing the original
machine after a failure. Each register separately retains its first bad
attempt. A failed check never edits, retries, or skips a choice. -/
namespace Q1.Progress.Evening.Monitor.AllWords
open CreditBridge CreditBridge.Lift Viability

structure Cursor (l : Launch) where
  ledger : Ledger l
  noOrigin : Option Nat
  rejected : Option Nat
  strict : Option Nat

variable {l : Launch} {v : Pair.Trace l} {i n : Nat} {x : Cursor l}

def initialCursor (l : Launch) : Cursor l := ⟨beginAt l,none,none,none⟩

def step (x : Cursor l) (k : Choice) : Cursor l :=
  let old := x.ledger
  let y := enter old k
  let h := endpoints old k
  ⟨y,mark x.noOrigin old.elapsed h,
    mark x.rejected old.elapsed (selected old.current k),
    mark x.strict old.elapsed (h && consistent old y k)⟩

def run (l : Launch) (p : List Choice) := p.foldl step (initialCursor l)

def atTime (v : Pair.Trace l) (n : Nat) := run l (Native.tape v.offer n)

theorem resume (l : Launch) (p q : List Choice) :
    run l (p ++ q) = q.foldl step (run l p) := by
  rw [run,List.foldl_append,run]

theorem snoc_run (l : Launch) (p : List Choice) (k : Choice) :
    run l (p ++ [k]) = step (run l p) k := resume l p [k]

structure Correct (v : Pair.Trace l) (n : Nat) (x : Cursor l) : Prop where
  ledger : x.ledger = atCut v n
  words : Alarm (fun i => ∀ c, Historical (v.channel c) i) n x.noOrigin
  guard : Alarm (Guard v) n x.rejected
  every : Alarm (FullStep v) n x.strict

theorem advance (old : Correct v i x) :
    Correct v (i+1) (step x (v.offer i)) := by
  constructor
  · change enter x.ledger (v.offer i) = _
    rw [old.ledger,next_ledger]
  · change Alarm _ _ (mark x.noOrigin x.ledger.elapsed (endpoints x.ledger (v.offer i)))
    rw [old.ledger]
    exact old.words.add (endpoints_iff v i)
  · change Alarm _ _ (mark x.rejected x.ledger.elapsed (selected x.ledger.current (v.offer i)))
    rw [old.ledger]
    exact old.guard.add (by
      change selected (bindAt v i) (v.offer i) = true ↔ _
      rw [selected_eq,permit_iff])
  · change Alarm _ _ (mark x.strict x.ledger.elapsed (endpoints x.ledger (v.offer i) &&
      consistent x.ledger (enter x.ledger (v.offer i)) (v.offer i)))
    rw [old.ledger,next_ledger]
    exact old.every.add (strict_iff v i)

theorem correct (cold : v.state 0 = Pair.initial l) (n : Nat) :
    Correct v n (atTime v n) := by
  induction n with
  | zero => exact ⟨initial_ledger cold,Alarm.zero _,Alarm.zero _,Alarm.zero _⟩
  | succ n ih =>
    rw [atTime,Native.tape_succ,snoc_run]
    exact advance ih

theorem words_iff (cold : v.state 0 = Pair.initial l) (n : Nat) :
    (atTime v n).noOrigin = none ↔ Backed v n := by
  rw [(correct cold n).words.cleared]
  exact ⟨fun h c i hi => h i hi c,fun h i hi c => h c i hi⟩

theorem guard_iff (cold : v.state 0 = Pair.initial l) (n : Nat) :
    (atTime v n).rejected = none ↔ Reach v n :=
  (correct cold n).guard.cleared

theorem full_pass (cold : v.state 0 = Pair.initial l) (n : Nat) :
    (atTime v n).strict = none ↔ Full v n :=
  (correct cold n).every.cleared

theorem full_first (cold : v.state 0 = Pair.initial l) (n j : Nat) :
    (atTime v n).strict = some j ↔ j < n ∧ Full v j ∧ ¬FullStep v j :=
  (correct cold n).every.first j

theorem guard_first (cold : v.state 0 = Pair.initial l) (n j : Nat) :
    (atTime v n).rejected = some j ↔ j < n ∧ Reach v j ∧ ¬Guard v j :=
  (correct cold n).guard.first j

theorem words_first (cold : v.state 0 = Pair.initial l) (n j : Nat) :
    (atTime v n).noOrigin = some j ↔
      j < n ∧ Backed v j ∧ ¬(∀ c, Historical (v.channel c) j) := by
  rw [(correct cold n).words.first]
  exact ⟨fun h => ⟨h.1,fun c i hi => h.2.1 i hi c,h.2.2⟩,
    fun h => ⟨h.1,fun i hi c => h.2.1 c i hi,h.2.2⟩⟩

#assert_proof_axioms resume
#assert_proof_axioms snoc_run
#assert_proof_axioms advance
#assert_proof_axioms correct
#assert_proof_axioms words_iff
#assert_proof_axioms guard_iff
#assert_proof_axioms full_pass
#assert_proof_axioms full_first
#assert_proof_axioms guard_first
#assert_proof_axioms words_first
end Q1.Progress.Evening.Monitor.AllWords
