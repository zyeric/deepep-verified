import ControlOrder
import PairedIff

/-! A channel is a slice of one launch. The F2 key's call, allocation and
device are logical zeroes within this isolated invocation. No address
injection or physical data transfer is implied. -/
namespace Q1.Progress.CreditBridge
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open Extra.Fifo

def link (a : Input) (c d : D) : ForwardCredit.Joint.Link 8 :=
  ⟨⟨0,0,d,c,0,0⟩,a.total d,4,2,a.cfg d⟩

abbrev spec (a : Input) (c d : D) (s : S) := (link a c d).column s

theorem valid (a : Input) (c d : D) : (link a c d).Valid :=
  fun s => ⟨by decide,by change 0 < 4; decide,by change 0 < 2; decide,a.formed d,fun r => a.size d r s,fun _ => rfl⟩

theorem sameHits (cfg : N9.ForwarderBatch.Inputs) (s : S) (k : Nat) :
    ForwardCredit.Nvl.hits cfg s k = N9.CoordinatorWindow.hits cfg s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ForwardCredit.Nvl.successor,ih,N9.CoordinatorWindow.hits]

theorem layout (a : Input) (c d : D) :
    ForwardCredit.Pipeline.Valid (link a c d) (a.policy d) := by
  refine ⟨valid a c d,fun r => ⟨valid a c d 0,a.policy_valid d r,rfl,rfl,?_,rfl⟩⟩
  change a.rows d r = ForwardCredit.Nvl.rows (a.cfg d r)
  simp only [Input.rows,N9.CoordinatorWindow.selected,ForwardCredit.Nvl.rows,Input.size,sameHits]

def row (x : World) (d : D) (s : S) (r : R) :=
  ForwardCredit.view s (x.endp d r).owner

def column (a : Input) (x : World) (c d : D) (s : S) : ForwardCredit.Port 8 :=
  ⟨(spec a c d s).key,a.total d s,x.ready d s,(x.wire d s).sent,x.tails d s,
    fun r => (x.ports d r).report s,fun r => (row x d s r).safe,
    fun r => (x.ports d r).retired,(x.scan d).exited,(x.scan d).issued s,x.heads s d⟩

def covered (x : World) (d : D) (s : S) (j : Nat) :=
  ((x.tx s).lane d).board.covers j

def present (x : World) (d : D) (s : S) (q : Nat) :=
  covered x d s q ∧ ∀ j, q < j → q % 4 = j % 4 → ¬ covered x d s j

structure AtCut (a : Input) (x : World) : Prop where
  ports : ∀ c d s, (column a x c d s).Safe 4
  inspected : ∀ d s r, (row x d s r).safe ≤ (row x d s r).inspected ∧
    (row x d s r).inspected ≤ x.tails d s
  bitmap : ∀ d s i, i < x.ready d s ↔ ∀ j, j ≤ i → covered x d s j
  locked : ∀ d s i, ((x.tx s).lane d).held = some i →
    (x.tx s).permit a s d i ∧ ¬ covered x d s i
  caches : ∀ d s w, (x.tx s).cache d w ≤ x.heads s d
  observed : ∀ d s r, (x.endp d r).owner.reportValue s = (x.ports d r).report s

variable {a : Input} {x : World} {d : D} {s : S} {r : R} {q i : Nat}

theorem rowBounds (v : x.Sound a) (d : D) (s : S) (r : R) :
    (x.ports d r).report s ≤ (row x d s r).safe ∧
    (row x d s r).safe ≤ (row x d s r).inspected ∧
    (row x d s r).inspected ≤ x.tails d s := by
  have ep := v.endp d r
  have h := ForwardCredit.localBounds ep.reached
    (src := s) (published := x.tails d s) ⟨ep.within s,ep.bound s⟩
  exact ⟨Nat.le_trans (Nat.le_of_eq (ForwardCredit.fields (x.endp d r).owner s).1.symm) h.1,h.2⟩

theorem portSafe (v : x.Sound a) (c d : D) (s : S) : (column a x c d s).Safe 4 := by
  have l := v.project.links d s
  refine ⟨l.reserved,⟨l.visible,l.submitted,l.readyBound⟩,l.landed,?_,?_,v.project.stopped d⟩
  · intro r
    obtain ⟨lo,mid,hi⟩ := rowBounds v d s r
    exact ⟨v.issued d r s,lo,Nat.le_trans mid hi⟩
  · intro r stopped
    have atEnd : (x.ports d r).report s = a.total d s := ((v.endp d r).bounds.ended stopped).2.2 s
    obtain ⟨lo,mid,hi⟩ := rowBounds v d s r
    exact ⟨atEnd,Nat.le_antisymm (Nat.le_trans mid (Nat.le_trans hi (v.tailBound d s)))
      (Nat.le_trans (Nat.le_of_eq atEnd.symm) lo)⟩

theorem atSound (v : x.Sound a) : AtCut a x := by
  refine ⟨portSafe v,fun d s r => (rowBounds v d s r).2,?_,
    fun d s i => ((v.tx s).lane d).holder i,fun d s w => (v.tx s).cache d w,
    fun d s r => ForwardCredit.reportValue (v.endp d r).reached s⟩
  intro d s i
  exact ⟨fun h _ le => .inl (Nat.lt_of_le_of_lt le h),fun full =>
    Nat.lt_of_not_ge fun bad => ((v.tx s).lane d).firstHole (full _ bad)⟩

theorem reachSafe (h : World.Reach a x) : AtCut a x := atSound (World.valid h)

theorem stepSafe (h : World.Reach a x) {o : Attempt} {y : World}
    (step : World.tick a o x = some y) : World.Reach a y ∧ AtCut a y :=
  let next := h.step ⟨o,step⟩
  ⟨next,reachSafe next⟩

theorem sameSlot (old : q < i) (slot : q % 4 = i % 4) : q + 4 ≤ i ∧ q / 4 < i / 4 := by
  omega

theorem resident (v : x.Sound a) (lo : x.heads s d ≤ q) (hi : q < x.tails d s) :
    present x d s q := by
  have l := v.project.links d s
  have ready : q < x.ready d s := Nat.lt_of_lt_of_le hi (Nat.le_trans l.visible l.submitted)
  refine ⟨.inl ready,?_⟩
  intro j old same mark
  have bound := (v.tx s).room d j (((v.tx s).lane d).marked j mark)
  have := (sameSlot old same).1
  omega

#assert_proof_axioms layout
#assert_proof_axioms reachSafe
#assert_proof_axioms stepSafe
#assert_proof_axioms resident
end Q1.Progress.CreditBridge
