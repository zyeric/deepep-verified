import NWPoll

/-! Exact eventual coverage of published values by actual proposals.
The initial version needs a separate tail test only if the word never
has a positive publication.  A cold start or history supplies a stronger
pointwise initial bound even on finite observers. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead Backed)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

variable {a : Input} {u : Run a} {i p q : Nat} {w : Word} {l : L}
    {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}

/-- A missing proposal needs no test.  An explicit proposal may rely
on the actual native floor at that site and tick. -/
def OffersAt (u : Run a) (i : Nat) (w : Word) (l : L) (p : Nat) : Prop :=
  ∀ x, (u.offer i).sample l = some x →
    w.value (u.cut p) ≤ max (floorAt (u.state i) (u.site i) w) x

theorem OffersAt.earlier (h : OffersAt u i w l q) (le : p ≤ q) :
    OffersAt u i w l p :=
  fun x raw => Nat.le_trans (Q1.Progress.Evening.monotone u w le) (h x raw)

theorem offersAt_iff (ask : AtRead u i w l) (le : p ≤ i) :
    OffersAt u i w l p ↔ w.value (u.cut p) ≤ u.values i w l := by
  rw [Q1.Progress.Evening.Interval.value ask,Q1.Progress.Evening.Interval.clip]
  constructor
  · intro h
    have hi := Q1.Progress.Evening.monotone u w le
    refine Nat.le_min.mpr ⟨hi,?_⟩
    cases raw : (u.offer i).sample l with
    | none => exact Nat.le_trans hi (Nat.le_max_right _ _)
    | some x => exact h x raw
  intro h x raw
  rw [raw] at h
  exact (Nat.le_min.mp h).2

def PostCoverage (v : Pair.Trace B) : Prop :=
  ∀ c w l, Often v c w l → ∀ p, 0 < p → Written v (.put c w p) →
    Eventually (fun i => AtRead (v.channel c) i w l → OffersAt (v.channel c) i w l p)

def InitialCoverage (v : Pair.Trace B) : Prop :=
  ∀ c w l, Often v c w l → (∀ p, 0 < p → ¬ Written v (.put c w p)) →
    Eventually (fun i => AtRead (v.channel c) i w l → OffersAt (v.channel c) i w l 0)

def SeedCoverage (v : Pair.Trace B) : Prop :=
  ∀ c w l i, AtRead (v.channel c) i w l → OffersAt (v.channel c) i w l 0

theorem SeedCoverage.initial (seed : SeedCoverage v) : InitialCoverage v :=
  fun c w l _ _ => ⟨0,fun i _ => seed c w l i⟩

theorem SeedCoverage.ofCold (cold : v.state 0 = Pair.initial B) : SeedCoverage v := by
  intro c w l i _ x _
  have init : (v.channel c).state 0 = World.initial (B.slice c) := congrFun cold c
  rw [Run.cut,init,Q1.Progress.Evening.Interval.zero]
  exact Nat.zero_le _

theorem SeedCoverage.ofHistory (history : ∀ n, Backed v n) : SeedCoverage v := by
  intro c w l i ask
  obtain ⟨j,_,eq⟩ := history (i+1) c i (Nat.lt_succ_self _) w l ask
  exact (offersAt_iff ask (Nat.zero_le i)).mpr
    (Nat.le_trans (Q1.Progress.Evening.monotone (v.channel c) w (Nat.zero_le j)) (Nat.le_of_eq eq))

theorem PostCoverage.covers (posts : PostCoverage v) (base : InitialCoverage v)
    {c : D} (often : Often v c w l) (wr : Written v (.put c w p)) :
    Eventually (fun i => AtRead (v.channel c) i w l → OffersAt (v.channel c) i w l p) := by
  by_cases pos : 0 < p
  · exact posts c w l often p pos wr
  have zero : p = 0 := by omega
  subst p
  by_cases later : ∃ t, 0 < t ∧ Written v (.put c w t)
  · obtain ⟨t,positive,post⟩ := later
    obtain ⟨n,tail⟩ := posts c w l often t positive post
    exact ⟨n,fun i ge ask => (tail i ge ask).earlier (Nat.zero_le t)⟩
  exact base c w l often (fun t positive post => later ⟨t,positive,post⟩)

theorem PostCoverage.visible (posts : PostCoverage v) (base : InitialCoverage v) (c : D) :
    (v.channel c).Visible := by
  intro w l stable
  by_cases often : Often v c w l
  · obtain ⟨a,fixed⟩ := stable
    obtain ⟨j,ja,wr,same⟩ := atState v c w a
    obtain ⟨n,tail⟩ := posts.covers base often wr
    refine ⟨max n a,?_⟩
    intro i ge ask
    have ai := Nat.le_trans (Nat.le_max_right n a) ge
    have ge' := Nat.le_trans (Nat.le_max_left n a) ge
    have low := (offersAt_iff ask (Nat.le_trans ja ai)).mp (tail i ge' ask)
    have eq := same.trans (fixed a i (Nat.le_refl _) ai)
    exact Nat.le_antisymm (Q1.Progress.Evening.Interval.upper _ _ _ _)
      (Nat.le_trans (Nat.le_of_eq eq.symm) low)
  apply Classical.byContradiction
  intro fail
  apply often
  intro n
  apply Classical.byContradiction
  intro never
  exact fail ⟨n,fun i ge ask => (never ⟨i,ge,ask⟩).elim⟩

theorem coversOfVisible (vis : ∀ c, (v.channel c).Visible) (c : D) (w : Word) (l : L)
    (p : Nat) :
    Eventually (fun i => AtRead (v.channel c) i w l → OffersAt (v.channel c) i w l p) := by
  obtain ⟨n,tail⟩ := vis c w l ((v.channel c).settles.of_eq
    (fun _ _ eq => congrArg (fun z => w.value z) eq))
  refine ⟨max n p,?_⟩
  intro i hi ask
  have le := Nat.le_trans (Nat.le_max_right n p) hi
  have eq := tail i (Nat.le_trans (Nat.le_max_left n p) hi) ask
  exact (offersAt_iff ask le).mpr
    (Nat.le_trans (Q1.Progress.Evening.monotone (v.channel c) w le) (Nat.le_of_eq eq.symm))

theorem postCoverage_iff_visible (v : Pair.Trace B) :
    PostCoverage v ∧ InitialCoverage v ↔ ∀ c, (v.channel c).Visible :=
  ⟨fun h => h.1.visible h.2,fun vis =>
    ⟨fun c w l _ p _ _ => coversOfVisible vis c w l p,
     fun c w l _ _ => coversOfVisible vis c w l 0⟩⟩

theorem postCoverage_of_seed (seed : SeedCoverage v) :
    PostCoverage v ↔ ∀ c, (v.channel c).Visible :=
  ⟨fun posts => posts.visible seed.initial,fun vis => ((postCoverage_iff_visible v).mpr vis).1⟩

theorem postCoverage_iff_arrivals (s : Stream v X) : PostCoverage v ↔ Arrivals v X :=
  (postCoverage_of_seed (SeedCoverage.ofHistory s.history)).trans (arrivals_iff s).symm

#assert_proof_axioms OffersAt
#assert_proof_axioms OffersAt.earlier
#assert_proof_axioms offersAt_iff
#assert_proof_axioms PostCoverage
#assert_proof_axioms InitialCoverage
#assert_proof_axioms SeedCoverage
#assert_proof_axioms SeedCoverage.initial
#assert_proof_axioms SeedCoverage.ofCold
#assert_proof_axioms SeedCoverage.ofHistory
#assert_proof_axioms PostCoverage.covers
#assert_proof_axioms PostCoverage.visible
#assert_proof_axioms coversOfVisible
#assert_proof_axioms postCoverage_iff_visible
#assert_proof_axioms postCoverage_of_seed
#assert_proof_axioms postCoverage_iff_arrivals
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
