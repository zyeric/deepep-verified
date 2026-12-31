import ProgressAudit

/-! Finite, history-sensitive elimination for the original attempt ticks.
The history records every offered instruction, including stuttering calls. -/
namespace Q1.Progress.Native
open CommVerify (replay Scheduled Reachable)

section Replay
variable {E X : Type} {f : E → X → Option X} {s x y z : X} {p q : List E}

theorem concat (first : replay f p x = some y) (q : List E) :
    replay f (p ++ q) x = replay f q y := by
  induction p generalizing x with
  | nil => cases Option.some.inj first; rfl
  | cons k p ih =>
    cases e : f k x with
    | none => simp [replay,e] at first
    | some v =>
      simpa only [List.cons_append,replay,e,Option.bind_some] using
        ih (x := v) (by simpa only [replay,e,Option.bind_some] using first)

theorem snoc (first : replay f p x = some y) {e : E} (last : f e y = some z) :
    replay f (p ++ [e]) x = some z := by
  rw [concat first]
  simp only [replay,last,Option.bind_some]

theorem splitAt (ran : replay f (p ++ q) s = some z) :
    ∃ y, replay f p s = some y ∧ replay f q y = some z := by
  induction p generalizing s with
  | nil => exact ⟨_,rfl,ran⟩
  | cons e p ih =>
    cases h : f e s with
    | none => simp [replay,h] at ran
    | some x =>
      obtain ⟨y,l,r⟩ := ih (s := x) (by simpa only [List.cons_append,replay,h,Option.bind_some] using ran)
      exact ⟨y,by simpa only [replay,h,Option.bind_some] using l,r⟩

theorem finite_iff : Reachable (Scheduled f) s z ↔ ∃ h, replay f h s = some z := by
  constructor
  · intro run
    induction run with
    | initial => exact ⟨[],rfl⟩
    | step _ edge ih =>
      obtain ⟨e,hit⟩ := edge
      obtain ⟨p,prior⟩ := ih
      exact ⟨p ++ [e],snoc prior hit⟩
  · rintro ⟨p,run⟩
    exact CommVerify.replay_reachable f .initial run

/-- Eliminate an actual replay by appending the very next event. The hypothesis
has the exact history leading to the pre-state, even if many led there. -/
theorem foldSteps (P : List E → X → Prop) (start : P [] s)
    (step : ∀ {h x o y}, replay f h s = some x → P h x → f o x = some y → P (h ++ [o]) y)
    (ran : replay f q s = some z) : P q z := by
  suffices aux : ∀ {p x}, replay f p s = some x → P p x →
      replay f q x = some z → P (p ++ q) z from aux (p := []) rfl start ran
  clear ran
  induction q with
  | nil =>
    intro p x _ hx endAt
    obtain rfl := Option.some.inj endAt
    simpa using hx
  | cons o q ih =>
    intro p x earlier hx run
    cases e : f o x with
    | none => simp [replay,e] at run
    | some y =>
      have tail : replay f q y = some z := by simpa only [replay,e,Option.bind_some] using run
      simpa only [List.append_assoc,List.singleton_append] using
        ih (snoc earlier e) (step earlier hx e) tail

end Replay

def tape {E : Type} (offer : Nat → E) (n : Nat) := (List.range n).map offer

theorem tape_succ {E : Type} (offer : Nat → E) (i) : tape offer (i+1) = tape offer i ++ [offer i] := by
  simp [tape,List.range_succ]

@[simp] theorem tape_length {E : Type} (offer : Nat → E) (n) : (tape offer n).length = n := by
  simp [tape]

theorem take_tape {E : Type} (offer : Nat → E) {i j : Nat} (le : i ≤ j) :
    (tape offer j).take i = tape offer i := by
  rw [tape,← List.map_take,List.take_range,Nat.min_eq_left le]
  rfl

abbrev Prefix (a : Input) (h : List Attempt) (x : World) :=
  replay (World.tick a) h (World.initial a) = some x

variable {a : Input} {h : List Attempt} {x y : World} {o : Attempt}

theorem reach : World.Reach a x ↔ ∃ h, Prefix a h x := finite_iff

theorem reached (ran : Prefix a h x) : World.Reach a x := reach.mpr ⟨_,ran⟩

theorem next (hx : World.Reach a x) (fire : World.tick a o x = some y) :
    World.Reach a y ∧ World.Move a x y := by
  refine ⟨hx.step ⟨o,fire⟩,?_⟩
  obtain rfl := Option.some.inj fire
  exact (World.valid hx).step _ _

theorem inductionOn (ran : Prefix a h x) (P : List Attempt → World → Prop)
    (init : P [] (World.initial a))
    (step : ∀ {p x o y}, Prefix a p x → World.Reach a x → P p x →
       World.tick a o x = some y → P (p ++ [o]) y) : P h x :=
  foldSteps P init (fun prior => step prior (reached prior)) ran

theorem every (u : Run a) (cold : u.state 0 = World.initial a) (i : Nat) :
    Prefix a (tape u.offer i) (u.state i) := by
  unfold Prefix
  rw [← cold]
  exact u.path i

theorem continueAt (ran : Prefix a h x) (u : Run a) (atX : u.state 0 = x) (n : Nat) :
    Prefix a (h ++ tape u.offer n) (u.state n) := by
  unfold Prefix
  rw [concat ran,← atX]
  exact u.path n

abbrev Global (b : Launch) (h : List Choice) (x : Pair.State) :=
  replay (Pair.tick b) h (Pair.initial b) = some x

variable {b : Launch} {p : List Choice} {z : Pair.State}

theorem globalReach : Pair.Reach b z ↔ ∃ p, Global b p z := finite_iff

theorem channel (run : Global b p z) (c : D) :
    Prefix (b.slice c) (p.map (fun k => k.atChannel c)) (z c) := by
  refine foldSteps (f := Pair.tick b) (s := Pair.initial b)
    (fun h x => Prefix (b.slice c) (h.map (fun k => k.atChannel c)) (x c)) ?_ ?_ run
  · rfl
  · intro h x o y _ ih edge
    rw [List.map_append,List.map_singleton]
    exact snoc ih (Pair.projectStep edge c)

theorem allChannels (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) (n : Nat) :
    Global b (tape v.offer n) (v.state n) := by
  unfold Global
  rw [← cold]
  exact v.replay n

theorem channel_tape (v : Pair.Trace b) (n) (c : D) :
    (tape v.offer n).map (fun k => k.atChannel c) = tape (v.channel c).offer n := by
  rw [tape,List.map_map]; rfl

#assert_proof_axioms concat
#assert_proof_axioms splitAt
#assert_proof_axioms reach
#assert_proof_axioms next
#assert_proof_axioms inductionOn
#assert_proof_axioms every
#assert_proof_axioms continueAt
#assert_proof_axioms channel
#assert_proof_axioms globalReach
#assert_proof_axioms allChannels
#assert_proof_axioms channel_tape
end Q1.Progress.Native
