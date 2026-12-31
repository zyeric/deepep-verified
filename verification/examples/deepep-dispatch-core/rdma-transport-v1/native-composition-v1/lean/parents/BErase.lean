import BResidual

/-! Erase token attempts only on a launch whose routing lists are empty.
This is a counterexample transformer, not a second execution engine. -/
namespace Q1.Progress.Native.Joint.Empty
variable {a : Input} {b : Launch} {x y : World} {k : Attempt}
variable {p : List Choice} {z : Pair.State}

def NoneRouted (a : Input) := ∀ d s, a.tokens d s = []

def initialTx (x : World) : World := {x with tx := fun _ => {}}

def quiet (o : Attempt) : Attempt :=
  match o.site with
  | .start .. => fresh .idle
  | _ => o

def suppress (k : Choice) : Choice := ⟨k.channel,quiet k.offer⟩

theorem unselected (k : Choice) (c : D) :
    (suppress k).atChannel c = quiet (k.atChannel c) := by
  by_cases same : k.channel = c
  · simp [Choice.atChannel,suppress,same]
  · simp [Choice.atChannel,suppress,same]; rfl

theorem zeroReady (empty : NoneRouted a) (hx : World.Reach a x) (d s) :
    x.ready d s = 0 := by
  have bound : x.ready d s ≤ a.total d s := ((World.valid hx).project.links d s).readyBound
  rw [Input.total,empty,List.length_nil] at bound
  omega

theorem word (empty : NoneRouted a) (hx : World.Reach a x) (w : Word) :
    Word.value ((initialTx x).cut a) w = Word.value (x.cut a) w := by
  cases w <;> try rfl
  exact (zeroReady empty hx _ _).symm

theorem asks (empty : NoneRouted a) (x : World) (l : L) (op : Site) :
    (initialTx x).asks a l op = x.asks a l op := by
  cases op <;> try rfl
  simp [World.asks,empty _ _]

theorem reads (empty : NoneRouted a) (hx : World.Reach a x) (o : Attempt) :
    (initialTx x).values a o = x.values a o := by
  funext w l
  simp only [World.values,asks empty,word empty hx]
  rfl

theorem tx (empty : NoneRouted a) (x : World) (o : Attempt) (s : S) :
    ((initialTx x).tx s).attempt a s ((initialTx x).heads s)
      ((quiet o).site.tx ((initialTx x).values a (quiet o)) s) = {} := by
  cases o with
  | mk site sample =>
    cases site <;> try rfl
    simp only [quiet,Site.tx]
    split <;> simp [Tx.attempt,initialTx,empty _ _]

theorem eraseTick (empty : NoneRouted a) (hx : World.Reach a x) (fire : World.tick a k x = some y) :
    World.tick a (quiet k) (initialTx x) = some (initialTx y) := by
  obtain rfl := Option.some.inj fire
  have initial : (initialTx x).ready = x.ready := by
    funext d s; exact (zeroReady empty hx d s).symm
  have t : (fun s => ((initialTx x).tx s).attempt a s ((initialTx x).heads s)
      ((quiet k).site.tx ((initialTx x).values a (quiet k)) s)) = fun _ => {} :=
    funext (tx empty x k)
  simp only [World.tick,World.advance]
  rw [t,initial,reads empty hx]
  cases k with
  | mk site sample =>
    cases site <;> rfl

theorem trace (zero : ∀ c, NoneRouted (b.slice c)) (run : Global b p z) :
    Global b (p.map suppress) (fun c => initialTx (z c)) := by
  refine foldSteps (f := Pair.tick b) (s := Pair.initial b)
    (fun h q => Global b (h.map suppress) (fun c => initialTx (q c))) ?_ ?_ run
  · rfl
  · intro before x k y path ih edge
    rw [List.map_append,List.map_singleton]
    apply snoc ih
    apply congrArg some
    funext c
    have comp := eraseTick (zero c) (reached (channel path c)) (Pair.projectStep edge c)
    rw [← unselected] at comp
    exact Option.some.inj comp

#assert_proof_axioms unselected
#assert_proof_axioms zeroReady
#assert_proof_axioms word
#assert_proof_axioms asks
#assert_proof_axioms reads
#assert_proof_axioms tx
#assert_proof_axioms eraseTick
#assert_proof_axioms trace
end Q1.Progress.Native.Joint.Empty
