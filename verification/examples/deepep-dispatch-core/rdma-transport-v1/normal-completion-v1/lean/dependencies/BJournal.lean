import BForkCut

/-! The same raw entries belong to every continuation of the measured
prefix. Absence at a known earlier index is a projection stutter with
no credit request on the selected column. -/
namespace Q1.Progress.Native.Joint.Observe
open Routed (recorded)
variable {a : Input} {u v : Run a} {c : D} {fuel i n : Nat} {j : Journal}

def line (u : Run a) (i : Nat) :=
  record a (u.state i) (u.offer i) (u.state (i+1))

def Kept (j : Journal) (u : Run a) (i : Nat) :=
  (i,line u i) ∈ j.reverseLog

def Captures (j : Journal) (u : Run a) :=
  ∀ i b, (i,b) ∈ j.reverseLog ↔ i < j.cut ∧ Stream.event u (watch a) i = some b

theorem preserves (c : D) (fuel : Nat) : Captures (inspect c fuel) (trace c) :=
  (faithful c fuel).1.records

theorem Captures.transfer (h : Captures j u) (same : CommonPast u v j.cut) : Captures j v := by
  intro t b
  rw [h]
  refine and_congr_right fun lt => ?_
  rw [Stream.event,same.states t (Nat.le_of_lt lt),same.offers t lt,same.states (t+1) lt]; rfl

theorem replays {p : List Choice} (actual : Realizes whole p) (chosen : Pair.Trace recorded)
    (same : Realizes chosen p) (cut : (inspect c fuel).cut = p.length) :
    Captures (inspect c fuel) (chosen.channel c) :=
  (preserves c fuel).transfer (by rw [cut]; exact actual.coincide same c)

theorem Captures.sound (h : Captures j u) {b : Entry} (seen : (i,b) ∈ j.reverseLog) :
    i < j.cut ∧ line u i = b ∧
    ((line u i).past ≠ (line u i).after ∨ (line u i).requested ≠ none) := by
  obtain ⟨lt,eq⟩ := (h i b).mp seen
  change (if (line u i).past = (line u i).after ∧ (line u i).requested = none then none
    else some (line u i)) = some b at eq
  split at eq
  · contradiction
  · rename_i no
    refine ⟨lt,Option.some.inj eq,?_⟩
    by_cases same : (line u i).past = (line u i).after
    · exact .inr (fun noneAt => no ⟨same,noneAt⟩)
    · exact .inl same

theorem Captures.kept (h : Captures j u) (lt : i < j.cut) :
    Kept j u i ↔ observe (u.state i) ≠ observe (u.state (i+1)) ∨
      readCredit a (u.state i) (u.offer i) ≠ none := by
  constructor
  · intro present
    exact (h.sound present).2.2
  · intro change
    refine (h _ _).mpr ⟨lt,?_⟩
    change (if observe (u.state i) = observe (u.state (i+1)) ∧
        readCredit a (u.state i) (u.offer i) = none then none else some (line u i)) = some _
    exact ite_eq_right (fun same => change.elim (fun neq => neq same.1) (fun neq => neq same.2))

theorem Captures.changed {α : Type} (h : Captures j u) (lt : i < j.cut) (f : Counters → α)
    (diff : f (observe (u.state i)) ≠ f (observe (u.state (i+1)))) : Kept j u i :=
  (h.kept lt).mpr (Or.inl (fun eq => diff (congrArg f eq)))

theorem Captures.grew (h : Captures j u) (lt : i < j.cut) (f : Counters → Nat)
    (up : f (observe (u.state i)) < f (observe (u.state (i+1)))) : Kept j u i :=
  h.changed lt f (Nat.ne_of_lt up)

#assert_proof_axioms preserves
#assert_proof_axioms Captures.transfer
#assert_proof_axioms replays
#assert_proof_axioms Captures.sound
#assert_proof_axioms Captures.kept
#assert_proof_axioms Captures.changed
#assert_proof_axioms Captures.grew
end Q1.Progress.Native.Joint.Observe
