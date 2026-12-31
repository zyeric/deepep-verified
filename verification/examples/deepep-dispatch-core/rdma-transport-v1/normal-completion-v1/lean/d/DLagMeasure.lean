import DNegativeEndpoint

/-! Isolate the DLagMeasure step of the lag example (D/negative leaf). -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open Tapes (firstL lastL)
open Extra.Fifo (Cross once)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem choices (i : Nat) (a : i ≠ 18) (b : i ≠ 19) : early.offer i = late.offer i :=
  unchanged i a b

def AllCurrent (v : Pair.Trace launch) : Prop :=
  (∀ c i l, ((v.channel c).offer i).sample l = none) ∧
  (∀ c i, (v.channel c).values i = current ((v.channel c).cut i)) ∧
  (∀ c n, Native.Backed (v.channel c) n)

theorem currentOffers : AllCurrent early ∧ AllCurrent late := by
  have applyFresh (v : Pair.Trace launch) (raw : ∀ c i l, ((v.channel c).offer i).sample l = none) :
      AllCurrent v := by
    refine ⟨raw,?_,fun c _ => Native.backedFresh (v.channel c) (fun j _ l => raw c j l)⟩
    intro c i
    funext w l
    exact World.latestLane _ _ _ _ _ (raw c i l)
  exact ⟨applyFresh early freshOffers.1,applyFresh late freshOffers.2⟩

theorem windows :
    (((early.channel 0).state 20).endp 0 0).window = ⟨1,1,0,0,1⟩ ∧
    (((late.channel 0).state 20).endp 0 0).window = ⟨1,0,0,0,1⟩ ∧
    (((early.channel 0).state 32).endp 0 0).window = ⟨2,2,2,1,2⟩ ∧
    (((late.channel 0).state 32).endp 0 0).window = ⟨2,2,2,1,2⟩ := by
  decide +kernel

theorem cuts :
    Cross (taken (early.channel 0) 0 0) 19 0 ∧ Cross (taken (early.channel 0) 0 0) 31 1 ∧
    Cross (taken (late.channel 0) 0 0) 31 0 ∧ Cross (taken (late.channel 0) 0 0) 31 1 := by
  unfold Cross
  decide +kernel

theorem actual :
    Actual early 0 0 32 firstL ∧ Actual early 0 0 32 lastL ∧
    Actual late 0 0 32 firstL ∧ Actual late 0 0 32 lastL := by
  have a : Copy (early.channel 0) 0 0 0 0 0 14 := by constructor <;> decide +kernel
  have b : Copy (early.channel 0) 0 0 1 0 1 25 := by constructor <;> decide +kernel
  have x : Copy (late.channel 0) 0 0 0 0 0 14 := by constructor <;> decide +kernel
  have y : Copy (late.channel 0) 0 0 1 0 1 25 := by constructor <;> decide +kernel
  obtain ⟨_,u,v,w⟩ := cuts
  exact ⟨⟨Tapes.actual.1.member,rfl,a,Nat.lt_trans (by decide : 0 < 1) u.2⟩,
    ⟨Tapes.actual.2.2.1.member,rfl,b,u.2⟩,⟨Tapes.actual.1.member,rfl,x,v.2⟩,
    ⟨Tapes.actual.2.2.1.member,rfl,y,w.2⟩⟩

#assert_proof_axioms choices
#print axioms choices
#assert_proof_axioms currentOffers
#print axioms currentOffers
#assert_proof_axioms windows
#print axioms windows
#assert_proof_axioms cuts
#print axioms cuts
#assert_proof_axioms actual
#print axioms actual
end Q1.Progress.Output.DispatchNegative.Lag
