import MNSourceFloor

/-! P7 reduces to history checks on explicit samples strictly inside
the current acquire interval. The clipped boundaries are proved from
the earlier sources on the supplied trace. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (clip floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000

variable {B : Launch} {v : Pair.Trace B} {i n x : Nat} {c : D} {w : Word} {l : L}

def acquireFloor (v : Pair.Trace B) (i : Nat) (c : D) (w : Word) : Nat :=
  floorAt (v.state i c) (v.offer i).offer.site w

def InteriorSources (v : Pair.Trace B) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ c w l x, Proposed v i c w l x →
    acquireFloor v i c w < x → x < w.value ((v.channel c).cut i) →
    WordSource v i c w x

theorem interiorValue (p : Proposed v i c w l x)
    (above : acquireFloor v i c w < x) (below : x < w.value ((v.channel c).cut i)) :
    (v.channel c).values i w l = x := by
  rw [p.value]
  change min (w.value ((v.channel c).cut i)) (max (acquireFloor v i c w) x) = x
  rw [Nat.max_eq_right (Nat.le_of_lt above),Nat.min_eq_right (Nat.le_of_lt below)]

theorem sourceOfProposed (cold : v.state 0 = Pair.initial B)
    (prior : EarlierSources (v.channel c) i) (p : Proposed v i c w l x)
    (interior : acquireFloor v i c w < x → x < w.value ((v.channel c).cut i) →
      WordSource v i c w x) :
    WordSource v i c w ((v.channel c).values i w l) := by
  have floor := floorSeen (Native.coldChannel v cold c) prior p.ask
  rw [Run.site,chosenOffer p.1] at floor
  change SeenValue (v.channel c) i w (acquireFloor v i c w) at floor
  rw [p.value]
  change WordSource v i c w (min (w.value ((v.channel c).cut i)) (max (acquireFloor v i c w) x))
  by_cases latest : w.value ((v.channel c).cut i) ≤ max (acquireFloor v i c w) x
  · rw [Nat.min_eq_left latest]
    exact wordSource_iff_seen.mpr seenLatest
  have inner : max (acquireFloor v i c w) x < w.value ((v.channel c).cut i) :=
    Nat.lt_of_not_ge latest
  rw [Nat.min_eq_right (Nat.le_of_lt inner)]
  by_cases floorWins : x ≤ acquireFloor v i c w
  · rw [Nat.max_eq_left floorWins]
    exact wordSource_iff_seen.mpr floor
  · have low := Nat.lt_of_not_ge floorWins
    rw [Nat.max_eq_right (Nat.le_of_lt low)]
    exact interior low (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) inner)

theorem prefixNoJump_iff_interior (cold : v.state 0 = Pair.initial B) :
    (∀ i, i < n → ∀ c w l x j, ¬ Jumped v i c w l x j) ↔ InteriorSources v n := by
  constructor
  · intro noJump i hi c w l x p above below
    have src := (prefixNoJump_iff_wordSources cold).mp noJump i hi c w l p.ask
    rw [interiorValue p above below] at src
    exact src
  · intro interior
    apply (prefixNoJump_iff_wordSources cold).mpr
    suffices total : ∀ i, i < n → ∀ c w l,
        SeenValue (v.channel c) i w ((v.channel c).values i w l) from
      fun i hi c w l _ => wordSource_iff_seen.mpr (total i hi c w l)
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi c w l
      by_cases ask : AtRead (v.channel c) i w l
      · apply wordSource_iff_seen.mp
        have chosen := chooseRead (v := v) (c := c) ask
        cases sample : (v.offer i).offer.sample l with
        | none =>
          apply defaultSource
          rw [chosenOffer chosen,sample]
        | some x =>
          have p : Proposed v i c w l x := by
            refine ⟨chosen,sample,?_⟩
            rw [AtRead,Run.site,chosenOffer chosen] at ask
            exact ask
          exact sourceOfProposed cold (fun j earlier => ih j earlier (Nat.lt_trans earlier hi) c)
            p (interior i hi c w l x p)
      · rw [Q1.Progress.Evening.unused ask]
        exact seenLatest

theorem p7_iff_interior (cold : v.state 0 = Pair.initial B) :
    (∀ i c w l x j, ¬ Jumped v i c w l x j) ↔ ∀ n, InteriorSources v n := by
  constructor
  · exact fun h n => (prefixNoJump_iff_interior cold).mp (fun i _ => h i)
  · exact fun h i => (prefixNoJump_iff_interior cold).mpr (h (i+1)) i (Nat.lt_succ_self _)

/-- The first missing-source tick cannot be caused by rounding to
either acquire endpoint. Earlier ticks need only the P7 condition. -/
theorem firstJump_interior {j : Nat} (cold : v.state 0 = Pair.initial B)
    (past : ∀ k, k < i → ∀ c w l x j, ¬ Jumped v k c w l x j)
    (jump : Jumped v i c w l x j) :
    acquireFloor v i c w < x ∧ x < w.value ((v.channel c).cut i) := by
  apply Classical.byContradiction
  intro notInside
  have prior : EarlierSources (v.channel c) i := by
    intro k hk w l
    by_cases ask : AtRead (v.channel c) k w l
    · exact wordSource_iff_seen.mp ((prefixNoJump_iff_wordSources cold).mp past k hk c w l ask)
    · rw [Q1.Progress.Evening.unused ask]
      exact seenLatest
  have sourced := sourceOfProposed cold prior jump.1
    (fun above below => (notInside ⟨above,below⟩).elim)
  exact (effectiveSource_iff_noJump cold jump.1.ask).mp sourced x j jump

#assert_proof_axioms interiorValue
#assert_proof_axioms sourceOfProposed
#assert_proof_axioms prefixNoJump_iff_interior
#assert_proof_axioms p7_iff_interior
#assert_proof_axioms firstJump_interior
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
