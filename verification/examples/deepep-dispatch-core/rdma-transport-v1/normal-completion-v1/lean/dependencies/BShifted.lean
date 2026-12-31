import BSwap

namespace Q1.Progress.Native.Joint.Swap
variable {B : Launch} {v w : Pair.Trace B} {c d : D} {s : S} {i n q : Nat}

theorem Swapped.fair (h : Swapped v w i) : v.Fair ↔ w.Fair := by
  constructor
  · intro fair e
    obtain ⟨k,on⟩ := (fair e).terminates
    apply fairAfter (n := max (i+2) k)
    change Complete _ ((w.state (max (i+2) k) e).cut _)
    rw [h.after (Nat.le_max_left _ _)]
    exact on _ (Nat.le_max_right _ _)
  · intro fair e
    obtain ⟨k,on⟩ := (fair e).terminates
    apply fairAfter (n := max (i+2) k)
    change Complete _ ((v.state (max (i+2) k) e).cut _)
    rw [← h.after (Nat.le_max_left _ _)]
    exact on _ (Nat.le_max_right _ _)

theorem Swapped.init (h : Swapped v w i) (cold : v.state 0 = Pair.initial B) :
    w.state 0 = Pair.initial B := (h.before (Nat.zero_le _)).trans cold

theorem Swapped.history (h : Swapped v w i) (cold : v.state 0 = Pair.initial B)
    (past : i < n) : tape v.offer n ≠ tape w.offer n := by
  intro eq
  have offer := firstPart cold (h.init cold) eq i past
  rw [h.choices,offers,ite_eq_left rfl] at offer
  exact h.distinct (congrArg Choice.channel offer)

theorem Swapped.atSecond (h : Swapped v w i) (active : (v.offer (i+1)).channel = c) :
    w.state i c = v.state (i+1) c ∧ w.state (i+1) c = v.state (i+2) c := by
  have off : (v.offer i).channel ≠ c := fun eq => h.distinct (eq.trans active.symm)
  have unchanged := Pair.isolated (v.step i) c off
  rw [h.before (Nat.le_refl _),h.worlds (i+1),states,ite_eq_left rfl,← runOne v (i+1)]
  exact ⟨unchanged.symm,sameInput unchanged.symm⟩

theorem Swapped.delayed (h : Swapped v w i) (active : (v.offer i).channel = c)
    (mark : CreditBridge.Mark (v.channel c) d s i q) :
    CreditBridge.Mark (w.channel c) d s (i+1) q := by
  obtain ⟨first,last⟩ := h.atFirst active
  change Installed (w.state (i+1) c) (w.state (i+2) c) d s q
  rw [first,last]
  exact mark

theorem Swapped.sooner (h : Swapped v w i) (active : (v.offer (i+1)).channel = c)
    (mark : CreditBridge.Mark (v.channel c) d s (i+1) q) :
    CreditBridge.Mark (w.channel c) d s i q := by
  obtain ⟨first,last⟩ := h.atSecond active
  change Installed (w.state i c) (w.state (i+1) c) d s q
  rw [first,last]
  exact mark

theorem Swapped.equallySafe (h : Swapped v w i)
    (cold : v.state 0 = Pair.initial B) (fair : v.Fair) (late : i+2 ≤ n) :
    v.state n = w.state n ∧ tape v.offer n ≠ tape w.offer n ∧
      Contract v ∧ Contract w ∧ AtTime v n ∧ AtTime w n :=
  ⟨(h.after late).symm,h.history cold (by omega),contract _ cold fair,
    contract _ (h.init cold) (h.fair.mp fair),safeAt _ cold _,safeAt _ (h.init cold) _⟩

#assert_proof_axioms Swapped.fair
#assert_proof_axioms Swapped.init
#assert_proof_axioms Swapped.history
#assert_proof_axioms Swapped.atSecond
#assert_proof_axioms Swapped.delayed
#assert_proof_axioms Swapped.sooner
#assert_proof_axioms Swapped.equallySafe
end Q1.Progress.Native.Joint.Swap
