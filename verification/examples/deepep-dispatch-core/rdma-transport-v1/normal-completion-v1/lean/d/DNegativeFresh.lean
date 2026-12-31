import DNegative

/-! The distinguishing runs need no stale sample. The window's credit
count is one example of information lost by the consumed-item table. -/
namespace Q1.Progress.Output.DispatchNegative
open Tapes (twin left firstL)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem unchanged (i : Nat) (a : i ≠ 18) (b : i ≠ 19) : left.offer i = together.offer i := by
  change Native.retain (Tapes.tape 0 1) (Pair.choose twin) i =
    Native.retain delayed (Pair.choose twin) i
  have keep (xs : List Choice) (k : Nat) (other : i ≠ k) (x : Choice) :
      Native.retain xs (Pair.choose twin) i =
        Native.retain (xs.set k x) (Pair.choose twin) i := by
    by_cases short : i < xs.length
    · have early : i < (xs.set k x).length := by rwa [List.length_set]
      simp only [Native.retain,dite_eq_left short,dite_eq_left early]
      exact (List.getElem_set_ne (Ne.symm other) early).symm
    · have past : (xs.set k x).length ≤ i := by
        rw [List.length_set]
        exact Nat.le_of_not_gt short
      exact (Native.past _ _ (Nat.le_of_not_gt short)).trans (Native.past _ _ past).symm
  exact (keep (Tapes.tape 0 1) 18 a ⟨0,fresh .idle⟩).trans (keep _ 19 b ⟨0,fresh .idle⟩)

def Fresh (v : Pair.Trace twin) : Prop :=
  ∀ c i l, ((v.channel c).offer i).sample l = none

theorem freshOffers : Fresh left ∧ Fresh together := by
  have base : Fresh left := by
    intro c i l
    change ((Native.retain (Tapes.tape 0 1) (Pair.choose twin) i).atChannel c).sample l = none
    unfold Tapes.tape Native.retain
    split
    · rw [List.getElem_map]
      unfold Choice.atChannel
      split <;> rfl
    · unfold Choice.atChannel
      split <;> rfl
  refine ⟨base,?_⟩
  intro c i l
  change ((together.offer i).atChannel c).sample l = none
  by_cases a : i = 18
  · subst i
    unfold Choice.atChannel
    split <;> rfl
  by_cases b : i = 19
  · subst i
    unfold Choice.atChannel
    split <;> rfl
  rw [← unchanged i a b]
  exact base c i l

def Latest (v : Pair.Trace twin) : Prop :=
  (∀ c i, (v.channel c).values i = current ((v.channel c).cut i)) ∧
  (∀ c n, Native.Backed (v.channel c) n)

theorem latestOfFresh {v : Pair.Trace twin} (h : Fresh v) : Latest v := by
  constructor
  · intro c i
    funext w l
    exact World.latestLane _ _ _ _ _ (h c i l)
  · intro c n
    exact Native.backedFresh _ (fun i _ l => h c i l)

/-- Field order is tail, done, head, credits, announcements. -/
theorem windows :
    (((left.channel 0).state 32).endp 0 0).window = ⟨2,2,2,2,2⟩ ∧
    (((together.channel 0).state 32).endp 0 0).window = ⟨2,2,2,1,2⟩ := by
  decide +kernel

theorem noFreshDecoder :
    ¬ ∃ predict : Nat → (D → R → Point → Option Item) → Item → Nat,
      ∀ (v : Pair.Trace twin) n e x, v.state 0 = Pair.initial twin → v.Fair → Fresh v →
        Latest v → v.Finished n → Line v 0 0 n e x → predict n (table v n) e = x.finish := by
  rintro ⟨predict,correct⟩
  obtain ⟨lf,rf,n,_,l,r,eq,⟨x,h,_,_,_,a⟩,⟨y,k,_,_,_,b⟩,_⟩ := common
  obtain ⟨f,g⟩ := freshOffers
  have splitRead := (correct left n firstL x rfl lf f (latestOfFresh f) l h).trans a
  have jointRead := (correct together n firstL y rfl rf g (latestOfFresh g) r k).trans b
  rw [eq] at splitRead
  exact (show 19 ≠ 31 by decide) (splitRead.symm.trans jointRead)

#assert_proof_axioms unchanged
#assert_proof_axioms freshOffers
#assert_proof_axioms latestOfFresh
#assert_proof_axioms windows
#assert_proof_axioms noFreshDecoder
#print axioms unchanged
#print axioms freshOffers
#print axioms latestOfFresh
#print axioms windows
#print axioms noFreshDecoder
end Q1.Progress.Output.DispatchNegative
