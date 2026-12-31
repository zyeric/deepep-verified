import AHCurrent

/-! Sharp condition when all future values must be current.
For a particular offered schedule the test must continue to hold,
since an unobserved row may retire before its first visit. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Recovery
variable {l : Launch} {v' w' : Pair.Trace l} {v : Run a}

def LivePrefix (v : Pair.Trace l) (n : Nat) :=
  ∀ c d, Reads (v.channel c) d n ∧ ReadyAt (v.channel c) d n
def AllCurrent (v : Pair.Trace l) (n : Nat) := ∀ c, FreshAfter (v.channel c) n

theorem LivePrefix.admissible (h : LivePrefix v' n) : Admissible v' n :=
  fun c d => ⟨(h c d).1,Available.viable (h c d).2⟩

theorem sameReady (same : Same u v n) (ok : ReadyAt u d n) : ReadyAt v d n := by
  rw [ReadyAt,board,←same.state (Nat.le_refl n)]
  exact ok

theorem LivePrefix.transfer (h : LivePrefix v' n) (cold : v'.state 0 = Pair.initial l)
    (same : SamePrefix v' w' n) : LivePrefix w' n :=
  fun c d => ⟨(same.channel c).reads (congrFun cold c) (h c d).1,
    sameReady (same.channel c) (h c d).2⟩

theorem currentForced (same : SamePrefix v' w' n) (now : AllCurrent w' n)
    (le : n ≤ i) (done : w'.Finished i) (all : ∀ c d, Exact (w'.channel c) c d i) :
    LivePrefix v' n := by
  intro c d
  obtain ⟨_,_,paired⟩ := all c d
  exact ⟨(must same le done all c d).1,sameReady (same.channel c).symm
    (freshNecessary paired.init le paired.reads (now c) (.inl (.inl ((done.complete c).exited d))))⟩

theorem Resumed.currentNecessary (h : Resumed v' w' n) (now : AllCurrent w' n) :
    LivePrefix v' n := by
  obtain ⟨k,_,done,_⟩ := h.finalTime
  apply currentForced h.preserved now (Nat.le_add_right _ k) done
  intro c d
  obtain ⟨series⟩ := h.stream c d
  exact ⟨_,_,(series.point _).paired⟩

theorem currentPath (start : v'.state 0 = Pair.initial l)
    (same : SamePrefix v' w' n) (fair : w'.Fair) (now : AllCurrent w' n)
    (eventually : Eventually w'.Finished) :
    Resumed v' w' n ↔ (∀ c d, Reads (v'.channel c) d n) ∧
      ∀ c d i, n ≤ i → ReadyAt (w'.channel c) d i := by
  have cold := same.1.symm.trans start
  obtain ⟨m,last⟩ := eventually
  constructor
  · intro h
    refine ⟨fun c d => (h.necessary c d).1,?_⟩
    intro c d i le
    obtain ⟨series⟩ := h.stream c d
    have later := last (max m i) (Nat.le_max_left _ _)
    have paired := (series.point (max m i)).paired
    exact freshNecessary paired.init (Nat.le_max_right _ _) paired.reads
      (fun j hj => now c j (Nat.le_trans le hj)) (.inl (.inl ((later.complete c).exited d)))
  rintro ⟨early,keeps⟩
  apply resumedOfReads start same fair
    ⟨max m (n+1),Nat.le_max_right _ _,last _ (Nat.le_max_left _ _)⟩
  intro c d i
  by_cases lt : i < n
  · exact (same.channel c).reads (congrFun start c) (early c d) i lt
  have le := Nat.le_of_not_gt lt
  exact currentRead (congrFun cold c) (keeps c d i le) (now c i le)

#assert_proof_axioms currentForced
#assert_proof_axioms Resumed.currentNecessary
#assert_proof_axioms currentPath
end Recovery
end Q1.Progress.CreditBridge.Lift
