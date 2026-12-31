import ProgressTerminal

namespace Q1.Progress

/-- A single logical action targets one channel. Distinct state, report
words, locks, reverse queues and receiver slots are assumed for each.
If resources are shared, they must still provide each channel's fairness. -/
structure Choice where
  channel : D
  offer : Attempt

def Choice.atChannel (k : Choice) (c : D) : Attempt :=
  if k.channel = c then k.offer else fresh .idle

theorem idle (a : Input) (x : World) (o : Attempt) (off : o.site = .idle) :
    World.tick a o x = some x := by
  simp [World.tick,World.advance,off,Site.tx,Tx.attempt,Site.port,Endpoint.tick,Site.wire,
    Wire.attempt,Wire.credit]

namespace Pair
abbrev State := D → World

def tick (a : Launch) (k : Choice) (x : State) : Option State :=
  some fun c =>
    let o := k.atChannel c
    (x c).advance (a.slice c) o.site ((x c).values (a.slice c) o)

def initial (a : Launch) : State := fun c => World.initial (a.slice c)

abbrev Reach (a : Launch) := CommVerify.Reachable (CommVerify.Scheduled (tick a)) (initial a)

variable {a : Launch} {x y : State}

theorem projectStep {k : Choice} (e : tick a k x = some y) (c : D) :
    World.tick (a.slice c) (k.atChannel c) (x c) = some (y c) := by
  obtain rfl := Option.some.inj e
  rfl

theorem isolated {k : Choice} (e : tick a k x = some y) (c) (other : k.channel ≠ c) :
    y c = x c := by
  have eq := projectStep e c
  exact Option.some.inj (eq.symm.trans (idle _ _ _ (by simp [Choice.atChannel,other,fresh])))

theorem project (h : Reach a x) (c) : World.Reach (a.slice c) (x c) := by
  induction h with
  | initial => exact .initial
  | step _ edge ih =>
    obtain ⟨_,fired⟩ := edge
    exact ih.step ⟨_,projectStep fired c⟩

structure Trace (a : Launch) where
  state : Nat → State
  offer : Nat → Choice
  origin : Reach a (state 0)
  step : ∀ i, tick a (offer i) (state i) = some (state (i+1))

namespace Trace
variable (u : Trace a)

def channel (c) : Run (a.slice c) where
  state i := u.state i c
  offer i := (u.offer i).atChannel c
  origin := project u.origin c
  step i := projectStep (u.step i) c

def Fair := ∀ c, (u.channel c).Fair

theorem both (fair : u.Fair) :
    Eventually (fun i => ∀ c, Complete (a.slice c) ((u.state i c).cut (a.slice c))) :=
  Eventually.fin _ (fun c => (fair c).terminates)

theorem remains (fair : u.Fair) :
    ∃ i, (∀ c, Complete (a.slice c) ((u.state i c).cut (a.slice c))) ∧
      ∀ j, i ≤ j → u.state j = u.state i := by
  obtain ⟨i,h⟩ := u.both fair
  have done := h i (Nat.le_refl _)
  exact ⟨i,done,fun j hj => funext fun c => (u.channel c).stays (i := i) (done c) j hj⟩

theorem replay (i) :
    CommVerify.replay (tick a) ((List.range i).map u.offer) (u.state 0) = some (u.state i) := by
  have append (xs : List Choice) (o : Choice) (w z : State)
      (history : CommVerify.replay (tick a) xs w = some z) :
      CommVerify.replay (tick a) (xs ++ [o]) w = tick a o z := by
    induction xs generalizing w with
    | nil =>
      have same := Option.some.inj history
      subst z; rfl
    | cons first rest ih =>
      simp only [CommVerify.replay,List.cons_append,tick,Option.bind_some] at history ⊢
      exact ih _ history
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,append _ _ _ _ ih]
    exact u.step i
end Trace

def order (a : Launch) : List (D × Site) :=
  (List.finRange 2).flatMap fun c => (roster (a.slice c)).map (fun k => (c,k))

def choose (a : Launch) (i : Nat) : Choice :=
  let k := cycle (order a) (0,.idle) i
  ⟨k.1,fresh k.2⟩

def round (hx : Reach a x) : Trace a where
  state i c := drive (a.slice c) (x c) (fun j => (choose a j).atChannel c) i
  offer := choose a
  origin := hx
  step _ := rfl

theorem fair (hx : Reach a x) : (round hx).Fair := by
  intro c
  let u := (round hx).channel c
  have noLag (i) : u.values i = current (u.cut i) := by
    have empty : (u.offer i).sample = fun _ => none := by
      change ((choose a i).atChannel c).sample = _
      unfold Choice.atChannel
      split <;> rfl
    change World.values (u.state i) (a.slice c) (u.offer i) = _
    rw [show u.offer i = fresh (u.offer i).site from by
          generalize u.offer i = o at *; cases o; simp [fresh]; exact empty]
    exact World.latestValues _ _ _
  have serviced (w) : u.FairKind w := by
    intro k _ t active
    have mem := listed (active t (Nat.le_refl _))
    have member : (c,k) ∈ order a := List.mem_flatMap.mpr
      ⟨c,List.mem_finRange _,List.mem_map.mpr ⟨k,mem,rfl⟩⟩
    obtain ⟨j,hj,hit⟩ := repeats (0,.idle) member t
    refine ⟨j,hj,?_⟩
    change ((choose a j).atChannel c).site = k
    simp [Choice.atChannel,choose,hit,fresh]
  exact ⟨serviced _,Run.latest noLag,serviced _,serviced _⟩

theorem continuation (hx : Reach a x) :
    ∃ offers y, CommVerify.replay (tick a) offers x = some y ∧ Reach a y ∧
      ∀ c, Complete (a.slice c) ((y c).cut (a.slice c)) := by
  obtain ⟨i,done⟩ := (round hx).both (fair hx)
  have e := (round hx).replay i
  exact ⟨_,_,e,CommVerify.replay_reachable _ hx e,done i (Nat.le_refl _)⟩

#assert_proof_axioms isolated
#assert_proof_axioms Trace.remains
#assert_proof_axioms fair
#assert_proof_axioms continuation
end Pair
end Q1.Progress
