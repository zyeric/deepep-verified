import BFrameCount

/-! One public measured client. The two measurement tools, their event logs
and the unbounded statement all refer to Execute.actual on recorded.
A finite observation is used only if its own completion flag is true. -/
namespace Q1.Progress.Native.Joint.Mapping.Archive
open CreditBridge
open Routed (recorded)
open Observe (whole)
variable {n fuel : Nat}

noncomputable abbrev series := currentLines recorded
abbrev steps (fuel : Nat) :=
  (Meter.measure recorded 0 fuel).active ++ (Meter.measure recorded 1 fuel).active

structure Full (n : Nat) : Prop where
  observed : Recorded whole n
  exact : Settled whole series n
  all : ∀ c d s, ∃ x, Booked whole series c d s n 4 0 x
  both : ∀ c, ∃ x y, Routes whole c x ∧ Booked whole series c 0 0 n 4 0 x ∧
    Booked whole series c 0 0 n 8 0 y ∧ Booked whole series c 0 0 n 8 4 y ∧
    x.mark < y.issue ∧ x.amount + 2 ≤ y.amount ∧
    x.amount < cache (whole.channel c) 0 0 y.token (y.pack+1)

theorem atEnd (done : End whole n) : Full n := by
  have seen := recordedEnd done
  refine ⟨seen,settle rfl _ done,?_,?_⟩
  · intro c d s
    obtain ⟨x,h⟩ := seen.every c d s
    exact ⟨x,booked done _ h (by decide) rfl⟩
  · intro c
    obtain ⟨x,y,a,b,r,rest⟩ := seen.dense c
    exact ⟨x,y,r,booked done _ a (by decide) rfl,booked done _ b (by decide) rfl,
      booked done _ b (by decide) rfl,rest⟩

theorem unbounded : Result whole ∧ Contract whole ∧ Eventually Full ∧
    (∀ i, ∃ m, FixedCompletion recorded (tape whole.offer i) (whole.state i) whole m) ∧
    (∀ t n, volume series t + (Potential.changes whole t n).length ≤ volume series (t+n)) := by
  obtain ⟨result,h,_,cost⟩ := standard recorded
  obtain ⟨n,after⟩ := h.finish
  exact ⟨result,h,⟨n,fun i le => atEnd (after i le)⟩,cost,frameBound connected series⟩

theorem verified (ok : (Execute.run "Q1" recorded fuel).complete = true) :
    let n := (Execute.run "Q1" recorded fuel).horizon
    let log := steps fuel
    Full n ∧ (∀ j, Full j ↔ n ≤ j) ∧ log.Nodup ∧ List.Perm log (Potential.changes whole 0 n) ∧
    log.length ≤ volume series n ∧
    (∀ i, i ∈ log ↔ Advance whole (whole.offer i).channel i) ∧
    ∀ i, i ∈ log → let c := (whole.offer i).channel
      ∃ d s b k, Location series c d s b i k ∧
        ∀ j, i < j → Lift.Recorded (whole.channel c) c d i ((series.line c d).point j).frames := by
  obtain ⟨seen,nodup,perm,each,_⟩ := Meter.archived ok
  refine ⟨atEnd seen.toEnd,fun j => ⟨fun h => (Execute.firstEnd ok j).mp h.observed.toEnd,
    fun le => atEnd ((Execute.firstEnd ok j).mpr le)⟩,nodup,perm,?_,each,?_⟩
  · have bound := frameBound connected series 0 (Execute.run "Q1" recorded fuel).horizon
    rw [Nat.zero_add] at bound
    exact Nat.le_trans (Nat.le_of_eq perm.length_eq) (Nat.le_trans (Nat.le_add_left _ _) bound)
  · intro i entry c
    obtain ⟨d,s,b,k,pos⟩ := locate connected series ((each i).mp entry)
    exact ⟨d,s,b,k,pos,fun j lt => ((series.line c d).point j).paired.record lt pos.event⟩

#assert_proof_axioms atEnd
#assert_proof_axioms unbounded
#assert_proof_axioms verified
end Q1.Progress.Native.Joint.Mapping.Archive
