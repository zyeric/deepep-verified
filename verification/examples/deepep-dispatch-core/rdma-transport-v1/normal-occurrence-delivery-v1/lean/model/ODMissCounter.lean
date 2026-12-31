import ODRFAck

/-! A counter updated before the native tick, from the actual request,
external proposal and the site's local floor. It remembers the number
of stale proposals that can affect this reader, not a guessed deadline. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

variable {a : Input} {u : Run a} {i j b : Nat} {w : Word} {l : L}
    {B : Launch} {v : Pair.Trace B}

def miss (a : Input) (x : World) (o : Attempt) (w : Word) (l : L) : Bool :=
  if x.asks a l o.site = some w then
    match o.sample l with
    | none => false
    | some t => decide (max (floorAt x o.site w) t < w.value (x.cut a))
  else false

def event (u : Run a) (w : Word) (l : L) (i : Nat) : Bool :=
  miss a (u.state i) (u.offer i) w l

theorem event_iff (u : Run a) (w : Word) (l : L) (i : Nat) :
    event u w l i = true ↔ AtRead u i w l ∧ u.values i w l ≠ w.value (u.cut i) := by
  by_cases ask : AtRead u i w l
  · rw [and_iff_right ask,Q1.Progress.Evening.Interval.value ask]
    unfold event miss
    unfold AtRead Run.site at ask
    rw [ite_eq_left ask]
    change (match (u.offer i).sample l with
      | none => false
      | some t => decide (max (floorAt (u.state i) (u.site i) w) t < w.value (u.cut i))) =
        true ↔ _
    cases raw : (u.offer i).sample l with
    | none =>
      simp [Q1.Progress.Evening.Interval.clip,Nat.min_eq_left (Nat.le_max_right _ _)]
    | some x =>
      simp only [Q1.Progress.Evening.Interval.clip,Option.getD_some,decide_eq_true_eq]
      omega
  unfold event miss
  have away := ask
  unfold AtRead Run.site at away
  rw [ite_eq_right away]
  simp [ask]

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if f i then count f i + 1 else count f i

theorem mono (f : Nat → Bool) (le : i ≤ j) : count f i ≤ count f j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [count]
    split <;> omega

theorem first_excess {f : Nat → Bool} {n : Nat} (over : b < count f n) :
    ∃ i, i < n ∧ count f i = b ∧ f i = true := by
  induction n with
  | zero => simp [count] at over
  | succ n ih =>
    by_cases prev : b < count f n
    · obtain ⟨i,below,atB,hit⟩ := ih prev
      exact ⟨i,Nat.lt_succ_of_lt below,atB,hit⟩
    rw [count] at over
    split at over
    · exact ⟨n,Nat.lt_succ_self _,by omega,by assumption⟩
    omega

theorem budget_iff (f : Nat → Bool) (b : Nat) :
    (∀ n, count f n ≤ b) ↔ ∀ i, f i = true → count f i < b := by
  constructor
  · intro cap i yes
    have step := cap (i+1)
    rw [count,ite_eq_left yes] at step
    exact step
  intro allow n
  apply Nat.le_of_not_gt
  intro over
  obtain ⟨i,_,atB,yes⟩ := first_excess over
  exact Nat.ne_of_lt (allow i yes) atB

theorem drains {f : Nat → Bool} (cap : ∀ n, count f n ≤ b) :
    Eventually (fun i => f i ≠ true) := by
  have stop := (budget_iff f b).mp cap
  suffices go : ∀ d i : Nat, b ≤ count f i + d →
      Eventually (fun j => f j ≠ true) from go b 0 (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro i le
    exact ⟨i,fun j ij hit => Nat.not_lt_of_ge
      (Nat.le_trans le (mono f ij)) (stop j hit)⟩
  | succ d ih =>
    intro i bound
    by_cases later : ∃ j, i ≤ j ∧ f j = true
    · obtain ⟨j,ge,hit⟩ := later
      have lo := mono f ge
      refine ih (j+1) ?_
      rw [count,ite_eq_left hit]
      omega
    exact ⟨i,fun j ge hit => later ⟨j,ge,hit⟩⟩

theorem exact_budget (f : Nat → Bool) :
    (∃ b, ∀ n, count f n ≤ b) ↔ Eventually (fun i => f i ≠ true) := by
  constructor
  · rintro ⟨b,cap⟩
    exact drains cap
  rintro ⟨t,tail⟩
  refine ⟨count f t,(budget_iff f _).mpr ?_⟩
  intro i hit
  have before : i+1 ≤ t := Nat.lt_of_not_ge fun ge => tail i ge hit
  have le := mono f before
  rw [count,ite_eq_left hit] at le
  exact le

def Bounded (v : Pair.Trace B) : Prop :=
  ∀ c w l, ∃ b, ∀ n, count (event (v.channel c) w l) n ≤ b

theorem bounded_iff (v : Pair.Trace B) :
    Bounded v ↔ ∀ c, (v.channel c).Visible := by
  constructor
  · intro bd c w l _
    obtain ⟨n,tail⟩ := (exact_budget _).mp (bd c w l)
    exact ⟨n,fun i ge ask => Classical.byContradiction fun ne =>
      tail i ge ((event_iff _ _ _ _).mpr ⟨ask,ne⟩)⟩
  intro vis c w l
  apply (exact_budget _).mpr
  obtain ⟨n,tail⟩ := vis c w l
    ((v.channel c).settles.of_eq (fun _ _ eq => congrArg (fun q => w.value q) eq))
  refine ⟨n,?_⟩
  intro i ge hit
  obtain ⟨ask,ne⟩ := (event_iff _ _ _ _).mp hit
  exact ne (tail i ge ask)

#assert_proof_axioms event_iff
#assert_proof_axioms mono
#assert_proof_axioms first_excess
#assert_proof_axioms budget_iff
#assert_proof_axioms drains
#assert_proof_axioms exact_budget
#assert_proof_axioms bounded_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
