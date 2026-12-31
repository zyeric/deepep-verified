import ODOfferGate
import VScanner

/-! Form choices causally from the actual native state and an arbitrary
proposed stream. Only a final flag probe of a retired reader can change.
No premise about accepted history or future service is required here. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Online
open N9.CoordinatorWindow.Projected (activeLane)
open Viability (blank)
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def target (x : World) (d : D) : Prop :=
  (x.scan d).exited = false ∧ (x.scan d).flags.isNone = true ∧
  (x.scan d).cursor = 7 ∧ (x.ports d 7).retired = true

instance (x : World) (d : D) : Decidable (target x d) := by
  unfold target
  infer_instance

def adjust (x : World) (o : Attempt) : Attempt :=
  {o with sample := match o.site with
    | .scan d =>
      if target x d then OfferGate.supply activeLane (blank (x.scan d)) o.sample
      else o.sample
    | _ => o.sample}

def issue (x : Pair.State) (k : Choice) : Choice :=
  ⟨k.channel,adjust (x k.channel) k.offer⟩

def before (B : Launch) (seed : Nat → Choice) : Nat → Pair.State
  | 0 => Pair.initial B
  | i+1 =>
    let x := before B seed i
    (Pair.tick B (issue x (seed i)) x).getD x

def generate (B : Launch) (seed : Nat → Choice) : Pair.Trace B where
  state := before B seed
  offer i := issue (before B seed i) (seed i)
  origin := .initial
  step _ := rfl

variable {B : Launch} {v : Pair.Trace B} {n : Nat}

theorem cold (B : Launch) (seed : Nat → Choice) :
    (generate B seed).state 0 = Pair.initial B := rfl

theorem selection (B : Launch) (seed : Nat → Choice) (i : Nat) :
    ((generate B seed).offer i).channel = (seed i).channel ∧
    ((generate B seed).offer i).offer.site = (seed i).offer.site := ⟨rfl,rfl⟩

theorem project (x : Pair.State) (k : Choice) (c : D) :
    (issue x k).atChannel c = adjust (x c) (k.atChannel c) := by
  by_cases h : k.channel = c
  · simp [issue,Choice.atChannel,h]
  simp [issue,Choice.atChannel,h]
  rfl

theorem applied {x : World} {o : Attempt} {d : D}
    (site : o.site = .scan d) (test : target x d) :
    (adjust x o).sample = OfferGate.supply activeLane (blank (x.scan d)) o.sample := by
  simp [adjust,site,test]

theorem changes {x : World} {o : Attempt} {l : L}
    (diff : (adjust x o).sample l ≠ o.sample l) :
    ∃ d, o.site = .scan d ∧ target x d ∧ (∃ s : S, l = activeLane s) ∧
      blank (x.scan d) l = true ∧ o.sample l ≠ some 0 ∧ (adjust x o).sample l = some 0 := by
  obtain ⟨site,raw⟩ := o
  cases site <;> try exact False.elim (diff rfl)
  rename_i d
  by_cases hit : target x d
  · refine ⟨d,rfl,hit,?_⟩
    have h := applied (o := ⟨.scan d,raw⟩) rfl hit
    rw [h] at diff ⊢
    exact OfferGate.change _ _ _ diff
  exact False.elim (diff (by simp [adjust,hit]))

def atStep (v : Pair.Trace B) (i : Nat) : Prop :=
  ∀ c d, ((v.offer i).atChannel c).site = .scan d → target (v.state i c) d →
    OfferGate.Ready activeLane (blank ((v.state i c).scan d)) ((v.offer i).atChannel c).sample

theorem byConstruction (B : Launch) (seed : Nat → Choice) (i : Nat) :
    atStep (generate B seed) i := by
  intro c d
  change ((issue (before B seed i) (seed i)).atChannel c).site = .scan d →
    target (before B seed i c) d →
    OfferGate.Ready activeLane (blank ((before B seed i c).scan d))
      ((issue (before B seed i) (seed i)).atChannel c).sample
  rw [project]
  intro site hit
  have h : ((seed i).atChannel c).site = .scan d := site
  rw [applied h hit]
  exact OfferGate.ready _ _ _

theorem sameTick {i : Nat} (h : atStep v i) :
    issue (v.state i) (v.offer i) = v.offer i := by
  have core : ∀ c, adjust (v.state i c) ((v.offer i).atChannel c) = (v.offer i).atChannel c := by
    intro c
    have test := h c
    generalize (v.offer i).atChannel c = o at test ⊢
    obtain ⟨site,raw⟩ := o
    cases site <;> try rfl
    rename_i d
    by_cases yes : target (v.state i c) d
    · have id : OfferGate.supply activeLane (blank ((v.state i c).scan d)) raw = raw :=
        (OfferGate.fixed_iff _ _ _).mpr (test d rfl yes)
      simp [adjust,yes,id]
    simp [adjust,yes]
  have eq := core (v.offer i).channel
  rw [Choice.atChannel,ite_eq_left rfl] at eq
  unfold issue
  rw [eq]

/-- Equal raw choices determine the same pre-state at the next boundary. -/
theorem sameState {u : Pair.Trace B} (initial : u.state 0 = v.state 0)
    (same : ∀ i, i < n → u.offer i = v.offer i) : u.state n = v.state n := by
  induction n with
  | zero => exact initial
  | succ j ih =>
    have step := u.step j
    rw [same j (Nat.lt_succ_self _),ih (fun i h => same i (Nat.lt_succ_of_lt h))] at step
    exact Option.some.inj (step.symm.trans (v.step j))

theorem causal {a b : Nat → Choice} (B : Launch)
    (same : ∀ i, i < n → a i = b i) :
    (generate B a).state n = (generate B b).state n ∧
    ∀ i, i < n → (generate B a).offer i = (generate B b).offer i := by
  induction n with
  | zero => exact ⟨rfl,fun i h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ j ih =>
    obtain ⟨state,kept⟩ := ih (fun i h => same i (Nat.lt_succ_of_lt h))
    have all : ∀ i, i < j+1 → (generate B a).offer i = (generate B b).offer i := by
      intro i lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | earlier
      · change issue ((generate B a).state i) (a i) = issue ((generate B b).state i) (b i)
        rw [state,same _ lt]
      exact kept i earlier
    exact ⟨sameState rfl all,all⟩

/-- No edits through n exactly when the original probes through n are ready.
There is no restriction on which channel or site is selected. -/
theorem unchanged (init : v.state 0 = Pair.initial B) (n : Nat) :
    (∀ i, i < n → (generate B v.offer).offer i = v.offer i) ↔
    (∀ i, i < n → atStep v i) := by
  constructor
  · intro same i lt
    have prior := sameState (u := generate B v.offer) (v := v) (n := i) init.symm
      (fun j h => same j (Nat.lt_trans h lt))
    have test := byConstruction B v.offer i
    unfold atStep at test
    rw [same i lt,prior] at test
    exact test
  intro ready
  induction n with
  | zero => exact fun i h => False.elim (Nat.not_lt_zero i h)
  | succ j ih =>
    have earlier := ih (fun i h => ready i (Nat.lt_succ_of_lt h))
    have prior := sameState (u := generate B v.offer) (v := v) init.symm earlier
    intro i lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | h
    · change issue ((generate B v.offer).state i) (v.offer i) = v.offer i
      rw [prior]
      exact sameTick (ready i lt)
    exact earlier i h

#assert_proof_axioms cold
#assert_proof_axioms selection
#assert_proof_axioms changes
#assert_proof_axioms byConstruction
#assert_proof_axioms causal
#assert_proof_axioms unchanged
#print axioms causal
#print axioms unchanged

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Online
