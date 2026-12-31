import AHRepair

/-! The same eight allowed offers handle all four channel/destination
pairs. The untouched channel gets the original Pair.idle behavior.
This finite input is for the continuation theorem only. -/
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

def turn (c d : D) := 4*c.val + 2*d.val

def offer (j : Fin 8) : Q1.Progress.Choice :=
  ⟨⟨j.val/4,by omega⟩,pulse ⟨j.val/2%2,by omega⟩⟩

def patch : List Q1.Progress.Choice := (List.finRange 8).map offer

@[simp] theorem patch_length : patch.length = 8 := by simp [patch]

theorem fits (c d : D) : turn c d + 2 ≤ 8 := by unfold turn; omega

def hit (c d : D) : Fin 8 := ⟨turn c d,by have := fits c d; omega⟩
def revisit (c d : D) : Fin 8 := ⟨turn c d+1,fits c d⟩

theorem on (c d : D) :
    (offer (hit c d)).atChannel c = pulse d ∧
    (offer (revisit c d)).atChannel c = pulse d := by
  rcases two c with rfl|rfl <;> rcases two d with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem off : ∀ c d : D, ∀ j : Fin 8,
    j.val < turn c d ∨ turn c d + 2 ≤ j.val →
      let site := ((offer j).atChannel c).site
      site = .idle ∨ site = .scan 0 ∧ (0 : D) ≠ d ∨ site = .scan 1 ∧ (1 : D) ≠ d := by
  decide +kernel

def Padded (v : Pair.Trace l) (n : Nat) :=
  (∀ j : Fin 8, v.offer (n+j.val) = offer j) ∧ ∀ c, FreshAfter (v.channel c) (n+8)

theorem Padded.plan (witness : Padded v' n) (c d : D) :
    Plan (v'.channel c) d n (n+turn c d) (n+8) := by
  have channel (j : Fin 8) :
      (v'.channel c).offer (n+j.val) = (offer j).atChannel c :=
    congrArg (fun k : Q1.Progress.Choice => k.atChannel c) (witness.1 j)
  have untouched (j : Nat) (lo : n ≤ j) (hi : j < n+8)
      (outside : j < n + turn c d ∨ n + turn c d+2 ≤ j) :
      Off (v'.channel c) d j := by
    let ix : Fin 8 := ⟨j-n,by omega⟩
    have index : n+ix.val = j := by simp [ix,Nat.add_sub_of_le lo]
    have now := channel ix
    rw [index] at now
    rw [Off,Run.site,now]
    rcases off c d ix (by omega) with idle | ⟨loc,neq⟩ | ⟨loc,neq⟩
    · exact .inl idle
    · exact .inr ⟨0,loc,neq⟩
    · exact .inr ⟨1,loc,neq⟩
  have room := fits c d
  refine ⟨by omega,by omega,(channel (hit c d)).trans (on c d).1,?_,?_,?_,witness.2 c⟩
  · rw [Nat.add_assoc]
    exact (channel (revisit c d)).trans (on c d).2
  · intro i lo hi
    exact untouched i lo (by omega) (.inl hi)
  intro i lo hi
  exact untouched i (by omega) hi (.inr lo)

def Admissible (v : Pair.Trace l) (n : Nat) := ∀ c d, Possible (v.channel c) d n
def SamePrefix (v w : Pair.Trace l) (n : Nat) :=
  v.state 0 = w.state 0 ∧ ∀ i, i < n → v.offer i = w.offer i

theorem SamePrefix.channel (same : SamePrefix v' w' n) (c : D) :
    Same (v'.channel c) (w'.channel c) n :=
  ⟨congrFun same.1 c,fun i lt => congrArg (fun k : Q1.Progress.Choice => k.atChannel c) (same.2 i lt)⟩

theorem Padded.every (padded : Padded w' n) (start : v'.state 0 = Pair.initial l)
    (matchAt : SamePrefix v' w' n) (ok : Admissible v' n) :
    ∀ c d i, ReadAt (w'.channel c) d i := by
  intro c d
  have early := transfer (matchAt.channel c) (congrFun start c) (ok c d)
  exact (padded.plan c d).repaired (congrFun (matchAt.1.symm.trans start) c) early.1 early.2

theorem must (same : SamePrefix v' w' n) (le : n ≤ i) (done : w'.Finished i)
    (all : ∀ c d, Exact (w'.channel c) c d i) : Admissible v' n :=
  fun c d => forced (same.channel c) le (done.complete c) (all c d)

#assert_proof_axioms Padded.every
#assert_proof_axioms must
end Recovery
end Q1.Progress.CreditBridge.Lift
