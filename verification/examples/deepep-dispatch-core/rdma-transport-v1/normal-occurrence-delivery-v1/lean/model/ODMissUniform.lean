import ODMissService

/-! One common cut for the actual raw proposals. This statement is the
unfolded body of the original SettledSamples, Proposed and clipped.
The nominal adapter imports LWFairness in a separate module. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (clip floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
variable {B : Launch} {v : Pair.Trace B}

theorem uniform (h : Bounded v) :
    ∃ n, ∀ i, n ≤ i → ∀ c, (v.channel c).values i = current ((v.channel c).cut i) :=
  Eventually.fin (fun c i => (v.channel c).values i = current ((v.channel c).cut i))
    (fun c => ((bounded_iff v).mp h c).fresh)

theorem expanded_iff (v : Pair.Trace B) :
    Bounded v ↔
      ∃ n, ∀ i, n ≤ i → ∀ (c : D) (w : Word) (l : L) (x : Nat),
        ((v.offer i).channel = c ∧ (v.offer i).offer.sample l = some x ∧
          (v.state i c).asks (B.slice c) l (v.offer i).offer.site = some w) →
        clip (w.value ((v.channel c).cut i))
          (floorAt (v.state i c) (v.offer i).offer.site w) (some x) = w.value ((v.channel c).cut i) := by
  have chosen {c : D} {i : Nat} (here : (v.offer i).channel = c) :
      (v.channel c).offer i = (v.offer i).offer := by
    change (v.offer i).atChannel c = _
    rw [Choice.atChannel,ite_eq_left here]
  constructor
  · intro bd
    obtain ⟨n,exactly⟩ := uniform bd
    refine ⟨n,?_⟩
    rintro i late c w l x ⟨here,sample,ask⟩
    have read : AtRead (v.channel c) i w l := by
      rw [AtRead,Run.site,chosen here]
      exact ask
    have actual := congrFun (congrFun (exactly i late c) w) l
    rw [Q1.Progress.Evening.Interval.value read,Run.site,chosen here,sample] at actual
    exact actual
  rintro ⟨n,tail⟩
  apply (bounded_iff v).mpr
  intro c w l _
  refine ⟨n,?_⟩
  intro i late ask
  have read : AtRead (v.channel c) i w l := ask
  have here : (v.offer i).channel = c := by
    by_cases eq : (v.offer i).channel = c
    · exact eq
    have site : (v.channel c).site i = .idle := by
      change ((v.offer i).atChannel c).site = _
      simp [Choice.atChannel,eq,fresh]
    simp [AtRead,site,World.asks] at read
  rw [AtRead,Run.site,chosen here] at read
  cases raw : (v.offer i).offer.sample l with
  | none =>
    have empty : ((v.channel c).offer i).sample l = none := by rw [chosen here,raw]
    exact World.latestLane _ _ _ _ _ empty
  | some x =>
    rw [Q1.Progress.Evening.Interval.value (show AtRead (v.channel c) i w l from ask),
      Run.site,chosen here,raw]
    exact tail i late c w l x ⟨here,raw,read⟩

#assert_proof_axioms uniform
#assert_proof_axioms expanded_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
