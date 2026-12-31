import ODMissCounter

/-! This filter inspects the pre-tick state, the outside candidate and
the counter before this tick. Equality to its own filtered proposal is
tested on the supplied trace. No replacement run appears in the theorem. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
variable {a : Input} {B : Launch} {v : Pair.Trace B}

abbrev Limits := Word → L → Nat

def filterLane (a : Input) (x : World) (o : Attempt) (spent cap : Limits) (l : L) :=
  match x.asks a l o.site with
  | none => o.sample l
  | some w =>
    if miss a x o w l = true ∧ cap w l ≤ spent w l then none else o.sample l

def filtered (a : Input) (x : World) (o : Attempt) (spent cap : Limits) : Attempt :=
  ⟨o.site,filterLane a x o spent cap⟩

theorem fixed (a : Input) (x : World) (o : Attempt) (spent cap : Limits) :
    filtered a x o spent cap = o ↔
      ∀ w l, miss a x o w l = true → spent w l < cap w l := by
  constructor
  · intro same w l hit
    by_cases ask : x.asks a l o.site = some w
    · have eq := congrArg (fun k : Attempt => k.sample l) same
      change filterLane a x o spent cap l = o.sample l at eq
      apply Nat.lt_of_not_ge
      intro over
      simp only [filterLane,ask,ite_eq_left (And.intro hit over)] at eq
      simp [miss,ask,←eq] at hit
    simp [miss,ask] at hit
  intro ok
  have same : filterLane a x o spent cap = o.sample := by
    funext l
    unfold filterLane
    cases ask : x.asks a l o.site with
    | none => rfl
    | some w =>
      have pass : ¬ (miss a x o w l = true ∧ cap w l ≤ spent w l) :=
        fun bad => Nat.not_le_of_gt (ok w l bad.1) bad.2
      exact ite_eq_right pass
  unfold filtered
  rw [same]

def spent (u : Run a) (i : Nat) : Limits :=
  fun w l => count (event u w l) i

def Admitted (u : Run a) (cap : Limits) : Prop :=
  ∀ i, filtered a (u.state i) (u.offer i) (spent u i) cap = u.offer i

theorem admitted_iff (u : Run a) (cap : Limits) :
    Admitted u cap ↔ ∀ w l n, count (event u w l) n ≤ cap w l := by
  refine ⟨fun h w l => (budget_iff _ _).mpr (fun i hit =>
    (fixed _ _ _ _ _).mp (h i) w l hit),?_⟩
  intro budget i
  apply (fixed _ _ _ _ _).mpr
  exact fun w l hit => (budget_iff _ _).mp (budget w l) i hit

theorem admitted_bounded (v : Pair.Trace B) :
    (∃ cap : D → Limits, ∀ c, Admitted (v.channel c) (cap c)) ↔ Bounded v := by
  constructor
  · rintro ⟨cap,h⟩ c w l
    exact ⟨cap c w l,(admitted_iff _ _).mp (h c) w l⟩
  intro h
  let cap : D → Limits := fun c w l => Classical.choose (h c w l)
  exact ⟨cap,fun c => (admitted_iff _ _).mpr
    (fun w l => Classical.choose_spec (h c w l))⟩

#assert_proof_axioms fixed
#assert_proof_axioms admitted_iff
#assert_proof_axioms admitted_bounded
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
