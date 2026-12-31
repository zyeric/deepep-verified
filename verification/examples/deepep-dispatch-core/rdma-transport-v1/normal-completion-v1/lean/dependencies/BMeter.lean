import BMeasure

namespace Q1.Progress.Native.Joint.Meter
open Potential (changes weight budget slack)
open Execute (actual localRuns)
variable {B : Launch} {c : D} {fuel n : Nat}

def success (B : Launch) (c : D) (fuel : Nat) :=
  done (B.slice c) (run B c fuel).last.world

def slots (B : Launch) (c : D) (fuel : Nat) :=
  (localSteps B c fuel).map (turn c)

def both (B : Launch) (fuel : Nat) := slots B 0 fuel ++ slots B 1 fuel

theorem member (ok : success B c fuel = true) (i : Nat) :
    i ∈ localSteps B c fuel ↔ Advance (actual B) c (turn c i) := by
  rw [observed]
  refine ⟨fun h => h.2,fun adv => ⟨?_,adv⟩⟩
  apply Nat.lt_of_not_ge
  intro le
  let p := (run B c fuel).last
  let u := localRuns B c
  have pos : p.world = u.state p.attempts :=
    (Stream.correct u (done (B.slice c)) (watch (B.slice c)) fuel).1.pos
  have finished : Complete (B.slice c) (p.world.cut (B.slice c)) :=
    ((Evaluate.Probe.mk 0 p.world).done_iff _).mp ok
  rw [pos] at finished
  have eq : Alternates c ((actual B).channel c) u := alternating (Execute.started B) c
  have ne := adv.effective.strict
  apply ne
  rw [Run.cut,Run.cut,eq.clock,eq.clock,(localTurn _ _).1,(localTurn _ _).2]
  have ended : Complete (B.slice c) (u.cut p.attempts) := finished
  rw [u.stays ended i le,u.stays ended (i+1) (Nat.le_succ_of_le le)]

theorem recorded (ok : success B c fuel = true) (j : Nat) :
    j ∈ slots B c fuel ↔ Advance (actual B) c j := by
  refine ⟨?_,fun adv => List.mem_map.mpr ⟨j/2,?_,?_⟩⟩
  · intro h
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
    exact (member ok i).mp mem
  · have pick : side j = c := adv.effective.chosen
    apply (member ok _).mpr
    rw [show turn c (j/2) = j by rw [← pick,turnAt]]
    exact adv
  · have pick : side j = c := adv.effective.chosen
    rw [← pick,turnAt]

theorem distinct (B : Launch) (c : D) (fuel : Nat) : (slots B c fuel).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_map.mpr
  apply (List.nodup_iff_pairwise_ne.mp (once B c fuel)).imp
  intro i j diff eq
  apply diff
  unfold turn at eq
  omega

theorem unique (B : Launch) (fuel : Nat) : (both B fuel).Nodup := by
  refine List.nodup_append.mpr ⟨distinct _ _ _,distinct _ _ _,?_⟩
  intro i left j right eq
  obtain ⟨k,_,e⟩ := List.mem_map.mp left
  obtain ⟨h,_,f⟩ := List.mem_map.mp right
  have bad := congrArg side (e.trans (eq.trans f.symm))
  rw [selectedTurn,selectedTurn] at bad
  contradiction

theorem measures (ok : ∀ c, success B c fuel = true) (endAt : End (actual B) n) :
    List.Perm (both B fuel) (changes (actual B) 0 n) := by
  apply (List.perm_ext_iff_of_nodup (unique _ _) (Potential.ordered _ _ _).2).mpr
  intro j
  rw [both,List.mem_append,recorded (ok 0),recorded (ok 1),Potential.each rfl,Nat.zero_add]
  have bound (e) (adv : Advance (actual B) e j) : j < n := by
    apply Nat.lt_of_not_ge
    intro le
    exact adv.effective.strict (by
      change ((actual B).state (j+1) e).cut _ = ((actual B).state j e).cut _
      rw [endAt.done.stays _ (Nat.le_succ_of_le le),endAt.done.stays _ le])
  constructor
  · rintro (a|b)
    · exact ⟨Nat.zero_le _,bound _ a,by rw [a.effective.chosen]; exact a⟩
    · exact ⟨Nat.zero_le _,bound _ b,by rw [b.effective.chosen]; exact b⟩
  · rintro ⟨_,_,adv⟩
    rcases two ((actual B).offer j).channel with h|h
    · left; rwa [h] at adv
    · right; rwa [h] at adv

theorem ceiling (ok : ∀ c, success B c fuel = true) (endAt : End (actual B) n) :
    weight B (Pair.initial B) + (both B fuel).length +
      2*slack B ((actual B).state n) ≤ budget B := by
  rw [(measures ok endAt).length_eq]
  have atZero : End (actual B) (0+n) := by rwa [Nat.zero_add]
  simpa only [Nat.zero_add,show (actual B).state 0 = Pair.initial B from rfl] using Potential.attained (t := 0) (n := n) atZero

#assert_proof_axioms member
#assert_proof_axioms recorded
#assert_proof_axioms distinct
#assert_proof_axioms unique
#assert_proof_axioms measures
#assert_proof_axioms ceiling
end Q1.Progress.Native.Joint.Meter
