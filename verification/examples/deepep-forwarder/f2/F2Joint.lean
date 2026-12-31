import F2Approval
import F2Packets
import F2Window

/-! One forwarder per row, with both source columns present. A reader
event is shared, including the true retirement action. Column-local
updates stutter in the other column, keeping the same frame numbers. -/
namespace ForwardCredit.Joint
open CommVerify CommVerify.Readers
open N9.ForwarderBatch (Inputs Event Source)

structure Link (n : Nat) where
  key : Key
  total : Source → Nat
  cap : Nat
  chunk : Nat
  lane : Fin n → Inputs

variable {n : Nat}

def Link.column (d : Link n) (src : Source) : Spec n :=
  ⟨{d.key with source := src},d.total src,d.cap,d.chunk,d.lane⟩

def Link.Valid (d : Link n) := ∀ src, ForwardCredit.Valid (d.column src)

abbrev System (n : Nat) := Source → State n
abbrev Label (n : Nat) := Source → Action n
abbrev PairFrame (n : Nat) := Reuse.Frame (System n) (Label n)

def startAt (d : Link n) : System n := fun src => initial (d.column src)
def Synced (s : System n) := ∀ src, (s src).lane = (s 0).lane

inductive Act (d : Link n) : System n → Label n → System n → Prop
  | row {s : System n} {r e u}
      (step : N9.ForwarderBatch.Step (d.lane r) ((s 0).lane r) e u)
      (supply : ∀ src, Supplied src (s src).published e) :
      Act d s (fun _ => .reader r e) (fun src => (s src).forward (d.column src) r u)
  | side {s : System n} {col a v}
      (edge : Step (d.column col) (s col) a v) (privateOp : ∀ r e, a ≠ .reader r e) :
      Act d s (fun src => if src = col then a else .idle)
        (fun src => if src = col then v else {s src with now := (s src).now+1})

abbrev Prefix (d : Link n) := Reuse.Trace (Act d) (startAt d)

def takeColumn (src : Source) (a : PairFrame n) : Frame n :=
  ⟨a.before src,a.action src,a.after src⟩

variable {d : Link n} {s t : System n} {a : Label n} {fs : List (PairFrame n)}

theorem split (same : Synced s) (edge : Act d s a t) :
    Synced t ∧ ∀ src, Step (d.column src) (s src) (a src) (t src) := by
  cases edge with
  | @row r e u step supply =>
    constructor
    · intro src
      simp only [State.forward,same src]
    · intro src
      refine .reader ?_ (supply src)
      rw [same src]
      exact step
  | @side col op v edge privateOp =>
    have fixed : v.lane = (s col).lane := by
      cases edge with
      | reader => exact False.elim (privateOp _ _ rfl)
      | _ => rfl
    constructor
    · intro src
      simp only
      split <;> split <;> simp only [fixed,same src,same col]
    · intro src
      by_cases eq : src = col
      · subst src
        simpa using edge
      · simp only [eq,↓reduceIte]
        exact .idle

theorem project (run : Prefix d s fs) :
    Synced s ∧ ∀ src, Run (d.column src) (s src) (fs.map (takeColumn src)) := by
  induction run with
  | initial => exact ⟨fun _ => rfl,fun _ => .initial⟩
  | append _ step ih =>
    obtain ⟨same,edges⟩ := split ih.1 step
    refine ⟨same,fun src => ?_⟩
    rw [List.map_append]
    exact (ih.2 src).append (edges src)

theorem safety (valid : d.Valid) (run : Prefix d s fs) :
    (∀ src, (port (d.column src) (s src)).Safe d.cap ∧ (s src).now = fs.length) ∧
    ∀ r, let lane := (s 0).lane r
      lane.nvlHead ≤ lane.nvlPublished ∧ lane.nvlPublished ≤ lane.nvlTail ∧
      lane.nvlTail ≤ Nvl.rows (d.lane r) ∧
      (lane.retiredBit = true → lane.nvlPublished = Nvl.rows (d.lane r) ∧
        ∀ src, (port (d.column src) (s src)).report r = d.total src) := by
  obtain ⟨same,localRun⟩ := project run
  constructor
  · exact fun src => ⟨projectPort (valid src) (localRun src).reachable,
      (length (localRun src)).trans (List.length_map _)⟩
  intro r lane
  have trace := rowRun (localRun 0) r
  have good := (valid 0).well r
  obtain ⟨head,tail,cap⟩ := Nvl.published good trace.reachable
  refine ⟨head,tail,cap,?_⟩
  intro ended
  refine ⟨(Nvl.finalRows good trace ended).1,?_⟩
  intro src
  have bit : (port (d.column src) (s src)).retired r = true := by
    change ((s src).lane r).retiredBit = true
    rw [same src]
    exact ended
  exact ((projectPort (valid src) (localRun src).reachable).retired r bit).1

/-- Projection of a real overwrite of either column of the pair.
The recovered local indices are indices in the synchronized history. -/
theorem paid (valid : d.Valid) (run : Prefix d s fs) (edge : Act d s a t)
    {src : Source} {w : Warp} {i q : Nat} (write : a src = .land w i)
    (old : q < i) (slot : q % d.cap = i % d.cap) :
    let xs := fs.map (takeColumn src)
    ∃ x l m h, Origin (d.column src) xs w ((s src).cache w) x l m h ∧ q < x.post.head ∧
      x.pre.head + d.chunk ≤ x.post.head ∧
      ∀ r, ∃ k j, Vote (d.column src) (xs.take l.val) r x.post.head k j := by
  have step := (split (project run).1 edge).2 src
  rw [write] at step
  exact authorized (valid src) ((project run).2 src) step old slot

#assert_proof_axioms split
#assert_proof_axioms project
#assert_proof_axioms safety
#assert_proof_axioms paid
end ForwardCredit.Joint
