import VScreen
import VSingle

/-! A fixed shape of materialized vectors. Each transition rebuilds the
bounded arrays to avoid keeping a chain of function closures. No native
state, execution counter, path, or earlier letter is stored in Packed. -/
namespace Q1.Progress.Viability.Screen
open CreditBridge CreditBridge.Lift
variable {a : Input} {d : D} {u v : Run a} {n j : Nat}

abbrev Row (a : Input) (d : D) (s : S) := Vector Bool (a.total d s + 1)
structure Rows (a : Input) (d : D) (s : S) where
  credit : Row a d s
  reports : Vector (Row a d s) 8

def materialize (h : Bits a d) (s : S) : Rows a d s :=
  ⟨Vector.ofFn (h s none),Vector.ofFn fun r => Vector.ofFn (h s (some r))⟩

def lookup {s : S} (rows : Rows a d s) (k : Key) (y : Level a d s) : Bool :=
  match k with
  | none => rows.credit[y.val]
  | some r => rows.reports[r.val][y.val]

theorem get (h : Bits a d) (s k y) :
    lookup (materialize h s) k y = h s k y := by
  cases k <;> simp [lookup,materialize]

structure Packed (a : Input) (d : D) where
  source0 : Rows a d 0
  source1 : Rows a d 1
  replay : Bool
  fresh : Bool
  history : Bool

def pack (h : Memory a d) : Packed a d :=
  ⟨materialize h.seen 0,materialize h.seen 1,h.replay,h.ready .fresh,h.ready .history⟩

def choose (p : Packed a d) (s : S) : Rows a d s :=
  Fin.cases (motive := fun i => Rows a d i) p.source0 (fun j =>
    Fin.cases (motive := fun i => Rows a d (Fin.succ i)) p.source1 (fun i => Fin.elim0 i) j) s

def unpack (p : Packed a d) : Memory a d :=
  ⟨fun s => lookup (choose p s),p.replay,fun
    | .fresh => p.fresh
    | .history => p.history⟩

theorem unpack_pack (h : Memory a d) : unpack (pack h) = h := by
  have row (s : S) : choose (pack h) s = materialize h.seen s := by
    rcases (show ∀ t : S, t = 0 ∨ t = 1 from by decide) s with rfl | rfl <;> rfl
  have eq : (fun s => lookup (choose (pack h) s)) = h.seen := by
    funext s k y
    rw [row,get]
  have modes : (fun m => match m with
      | Mode.fresh => (pack h).fresh
      | Mode.history => (pack h).history) = h.ready := by
    funext m
    cases m <;> rfl
  unfold unpack
  rw [eq,modes]
  rfl

def step (p : Packed a d) (x : Letter a d) := pack (advance (unpack p) x)

def prefixLetters (u : Run a) (d : D) (n : Nat) := (List.range n).map (label u d)
def track (u : Run a) (d : D) (n : Nat) :=
  (prefixLetters u d n).foldl step (pack (empty a d))

theorem record (u : Run a) (d n) :
    track u d n = pack (read u d n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold track prefixLetters
    rw [List.range_succ,List.map_append,List.foldl_append]
    change step (track u d n) (label u d n) = _
    rw [ih,step,unpack_pack]
    rfl

theorem packed_iff (init : u.state 0 = World.initial a) (m c d n) :
    accept (unpack (track u d n)) m = true ↔ CanFinish m u c d n := by
  rw [record,unpack_pack,test init,viable_iff init]

def SameCode (u : Run a) (v : Run a) (d : D) (n j : Nat) :=
  track u d n = track v d j

/-- Right-invariance under equal, already projected, subsequent letters.
No equality of raw suffix executions follows from this relation. -/
theorem right (same : SameCode u v d n j)
    (xs : List (Letter a d)) :
    (prefixLetters u d n ++ xs).foldl step (pack (empty a d)) =
    (prefixLetters v d j ++ xs).foldl step (pack (empty a d)) := by
  rw [List.foldl_append,List.foldl_append]
  exact congrArg (xs.foldl step) same

#assert_proof_axioms unpack_pack
#assert_proof_axioms record
#assert_proof_axioms packed_iff
#assert_proof_axioms right
end Q1.Progress.Viability.Screen
