import AHAvailability

/-! One finite sequence of original fresh scanner offers for all
four units, before invoking normal fair service. Its existence never
changes the result for a prescribed suffix. -/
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
variable {l : Launch} {v' w' : Pair.Trace l}

def startAt (c d : D) := 30*c.val + 15*d.val

def order (j : Fin 60) : Q1.Progress.Choice :=
  ⟨⟨j.val/30,by omega⟩,fresh (.scan ⟨j.val/15%2,by omega⟩)⟩

def sweep : List Q1.Progress.Choice := (List.finRange 60).map order

@[simp] theorem sweep_length : sweep.length = 60 := by simp [sweep]

def service (c d : D) (j : Fin 15) : Fin 60 := ⟨startAt c d+j.val,by unfold startAt; omega⟩

set_option maxHeartbeats 1000000 in
theorem hitOrder : ∀ c d : D, ∀ j : Fin 15,
    ((order (service c d j)).atChannel c).site = .scan d := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem priorOrder : ∀ c d : D, ∀ j : Fin 60, j.val < startAt c d →
      let site := ((order j).atChannel c).site
      site = .idle ∨ site = .scan 0 ∧ (0 : D) ≠ d ∨ site = .scan 1 ∧ (1 : D) ≠ d := by
  decide +kernel

theorem freshOrder (j : Fin 60) (c : D) :
    ∃ k, (order j).atChannel c = fresh k := by
  unfold Q1.Progress.Choice.atChannel
  split <;> exact ⟨_,rfl⟩

def Swept (v : Pair.Trace l) (n : Nat) :=
  (∀ j : Fin 60, v.offer (n+j.val) = order j) ∧ AllCurrent v (n+60)

theorem Swept.current (witness : Swept w' n) : AllCurrent w' n := by
  intro c i le
  by_cases hi : n+60 ≤ i
  · exact witness.2 c i hi
  let j : Fin 60 := ⟨i-n,by omega⟩
  have ix : n+j.val = i := by simp [j,Nat.add_sub_of_le le]
  have eq : (w'.channel c).offer (n+j.val) = (order j).atChannel c :=
    congrArg (fun k : Q1.Progress.Choice => k.atChannel c) (witness.1 j)
  rw [ix] at eq
  obtain ⟨k,freshAt⟩ := freshOrder j c
  rw [Run.values,eq,freshAt]; exact World.latestValues _ _ _

theorem Swept.every (witness : Swept w' n) (start : v'.state 0 = Pair.initial l)
    (same : SamePrefix v' w' n) (ok : LivePrefix v' n) :
    ∀ c d i, ReadAt (w'.channel c) d i := by
  intro c d
  have earlier := ok.transfer start same c d
  have channel (j : Fin 60) :
      (w'.channel c).site (n+j.val) = ((order j).atChannel c).site :=
    congrArg (fun k : Q1.Progress.Choice => (k.atChannel c).site) (witness.1 j)
  have room : startAt c d+15 ≤ 60 := by unfold startAt; omega
  apply scanRange (congrFun (same.1.symm.trans start) c) earlier.1 earlier.2
    (witness.current c) (Nat.le_add_right n (startAt c d))
  · intro i lo hi
    let j : Fin 60 := ⟨i-n,by omega⟩
    have ix : n+j.val = i := by simp [j,Nat.add_sub_of_le lo]
    have eq := channel j
    rw [ix] at eq
    rw [Off,eq]
    rcases priorOrder c d j (by omega) with idle | ⟨loc,neq⟩ | ⟨loc,neq⟩
    · exact .inl idle
    · exact .inr ⟨0,loc,neq⟩
    · exact .inr ⟨1,loc,neq⟩
  intro i lt
  let j : Fin 15 := ⟨i,lt⟩
  rw [Nat.add_assoc]
  exact (channel (service c d j)).trans (hitOrder c d j)

theorem Swept.iffLive (witness : Swept w' n) (start : v'.state 0 = Pair.initial l)
    (same : SamePrefix v' w' n) (fair : w'.Fair) (done : ∃ m, n < m ∧ w'.Finished m) :
    Resumed v' w' n ↔ LivePrefix v' n :=
  ⟨fun h => h.currentNecessary witness.current,
   fun good => resumedOfReads start same fair done (witness.every start same good)⟩

#assert_proof_axioms Swept.every
#assert_proof_axioms Swept.iffLive
end Recovery
end Q1.Progress.CreditBridge.Lift
