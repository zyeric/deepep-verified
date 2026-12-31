import ODMissCapacity

/-! A policy may force current when an effective stale attempt would
overspend, without changing the grant, the site or any other lane. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
set_option maxRecDepth 32768
set_option maxHeartbeats 3400000

variable {a : Input} {B : Launch} {v : Pair.Trace B}

theorem filtered_miss (a : Input) (x : World) (o : Attempt) (p b : Limits)
    (w : Word) (l : L) :
    miss a x (filtered a x o p b) w l = true ↔
      miss a x o w l = true ∧ p w l < b w l := by
  have site : (filtered a x o p b).site = o.site := rfl
  by_cases ask : x.asks a l o.site = some w
  · by_cases block : miss a x o w l = true ∧ b w l ≤ p w l
    · have none : (filtered a x o p b).sample l = Option.none := by
        change filterLane a x o p b l = _
        simp only [filterLane,ask,ite_eq_left block]
      have no : ¬ p w l < b w l := Nat.not_lt_of_ge block.2
      simp [miss,site,none,no]
    have same : (filtered a x o p b).sample l = o.sample l := by
      change filterLane a x o p b l = _
      simp only [filterLane,ask,ite_eq_right block]
    have eq : miss a x (filtered a x o p b) w l = miss a x o w l := by
      unfold miss
      rw [site,same]
    rw [eq]
    exact ⟨fun h => ⟨h,Nat.lt_of_not_ge (fun ge => block ⟨h,ge⟩)⟩,And.left⟩
  simp [miss,site,ask]

theorem twice (a : Input) (x : World) (o : Attempt) (p b : Limits) :
    filtered a x (filtered a x o p b) p b = filtered a x o p b :=
  (fixed _ _ _ _ _).mpr fun w l hit => ((filtered_miss a x o p b w l).mp hit).2

structure Frame where
  state : Pair.State
  paid : D → Limits

def limit (b : Nat) : Limits := fun _ _ => b

def issue (B : Launch) (b : Nat) (r : Frame) (k : Choice) : Choice :=
  ⟨k.channel,filtered (B.slice k.channel) (r.state k.channel) k.offer
      (r.paid k.channel) (limit b)⟩

theorem projects (B : Launch) (b : Nat) (r : Frame) (k : Choice) (c : D) :
    (issue B b r k).atChannel c =
      filtered (B.slice c) (r.state c) (k.atChannel c) (r.paid c) (limit b) := by
  by_cases here : k.channel = c
  · subst c
    simp [issue,Choice.atChannel]
  have other : (issue B b r k).channel ≠ c := here
  rw [Choice.atChannel,ite_eq_right other,Choice.atChannel,ite_eq_right here]
  symm
  apply (fixed _ _ _ _ _).mpr
  intro w l hit
  simp [miss,fresh,World.asks] at hit

def advance (B : Launch) (r : Frame) (k : Choice) : Frame :=
  ⟨fun c =>
    let o := k.atChannel c
    (r.state c).advance (B.slice c) o.site ((r.state c).values (B.slice c) o),
   fun c w l => if miss (B.slice c) (r.state c) (k.atChannel c) w l
      then r.paid c w l + 1 else r.paid c w l⟩

def frame (B : Launch) (b : Nat) (initial : Pair.State) (raw : Nat → Choice) : Nat → Frame
  | 0 => ⟨initial,fun _ _ _ => 0⟩
  | i+1 =>
      let r := frame B b initial raw i
      advance B r (issue B b r (raw i))

def build {x : Pair.State} (start : Pair.Reach B x) (b : Nat)
    (raw : Nat → Choice) : Pair.Trace B where
  state i := (frame B b x raw i).state
  offer i := issue B b (frame B b x raw i) (raw i)
  origin := start
  step _ := rfl

#assert_proof_axioms filtered_miss
#assert_proof_axioms twice
#assert_proof_axioms projects
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
