import ProgressWorld

namespace Q1.Progress
open N9.CoordinatorWindow.Projected (activeLane laneSource)
open N9.ForwarderBatch (State Phase)

/-- A site is offered even if disabled. Each performing lane has at most
one load here. 'none' requests the current word, 'some' requests a possibly
older value. Acquires also have a lower bound, the cached RDMA tail
or the receiver's consumed NVL prefix. -/
structure Attempt where
  site : Site
  sample : L → Option Nat := fun _ => none

namespace World

def asks (x : World) (a : Input) (l : L) : Site → Option Word
  | .start s t =>
    let d := laneSource l
    if l.val < 2 ∧ t ∈ a.tokens d s ∧ (x.tx s).packed t = false ∧
        (x.tx s).prior a s t ∧ (x.tx s).cache d (Input.warp t) + 4 ≤ a.ticket d s t
    then some (.credit d s) else none
  | .submit d s =>
    if l = 0 ∧ (x.wire d s).sent < a.total d s then some (.ready d s) else none
  | .run d r =>
    let f := (x.endp d r).owner
    match f.phase with
    | .nvlRoom => if l = 0 ∧ ¬ f.hasNvlRoom (a.cfg d r) then some (.nvlHead d r) else none
    | .poll =>
      if l = activeLane f.candidate ∧ 0 < f.remaining f.candidate ∧
          f.rdmaHead f.candidate = f.rdmaTail f.candidate
      then some (.published d f.candidate) else none
    | _ => none
  | .receive d r =>
    if l = 0 ∧ (x.endp d r).copying = none ∧ (x.ports d r).done < a.rows d r
    then some (.nvlTail d r) else none
  | .scan d =>
    let b := x.scan d
    if b.exited then none else if h : b.cursor < 8 then
      let r : R := ⟨b.cursor,h⟩
      match b.flags with
      | none => some (.retired d r)
      | some skip => if skip l then none else some (.report d r (laneSource l))
    else none
  | _ => none

def values (x : World) (a : Input) (offer : Attempt) (w : Word) (l : L) :=
  let v := w.value (x.cut a)
  if x.asks a l offer.site = some w then
    let raw := min (Option.getD (offer.sample l) v) v
    match offer.site, w with
    | .run d r, .published _ s => min v (max ((x.endp d r).owner.rdmaTail s) raw)
    | .receive d r, .nvlTail .. => min v (max (x.ports d r).done raw)
    | _, _ => raw
  else v

theorem latestLane (x : World) (a : Input) (o : Attempt) (w l) (f : o.sample l = none) :
    x.values a o w l = w.value (x.cut a) := by
  simp only [values,f,Option.getD_none,Nat.min_self]
  split
  · split
    · exact Nat.min_eq_left (Nat.le_max_right _ _)
    · exact Nat.min_eq_left (Nat.le_max_right _ _)
    · rfl
  · rfl

theorem latestValues (x : World) (a : Input) (k : Site) :
    x.values a ⟨k,fun _ => none⟩ = current (x.cut a) := by
  funext w l
  exact latestLane _ _ _ _ _ rfl

/-- Nonregression is part of the acquire contract. The caller supplies a
candidate stale value. Read-from is outside this model. A legal sample in
the interval is left intact. The bound on NVL is needed by the != test. -/
theorem nvlAcquire {x : World} {a : Input} (v : x.Sound a) (d r sample) :
    let n := x.values a ⟨.receive d r,sample⟩ (.nvlTail d r) 0
    let p := x.ports d r
    p.done ≤ n ∧ n ≤ p.tail ∧ (n ≠ p.done ↔ p.done < n) := by
  have hi : (x.ports d r).done ≤ (x.ports d r).tail := ((v.endp d r).bounds.limit).2.1
  simp only [values,Word.value,cut]
  split <;> omega

theorem rdmaAcquire {x : World} {a : Input} (v : x.Sound a) (d r s sample) :
    let n := x.values a ⟨.run d r,sample⟩ (.published d s) (activeLane s)
    ((x.endp d r).owner.rdmaTail s) ≤ n ∧ n ≤ x.tails d s := by
  have hi : (x.endp d r).owner.rdmaTail s ≤ x.tails d s := (v.endp d r).within s
  simp only [values,Word.value,cut]
  split <;> omega

#assert_proof_axioms nvlAcquire
#assert_proof_axioms rdmaAcquire

def tick (a : Input) (offer : Attempt) (x : World) : Option World :=
  some (x.advance a offer.site (x.values a offer))

abbrev Reach (a : Input) := CommVerify.Reachable (CommVerify.Scheduled (tick a)) (initial a)

theorem valid {a : Input} {x : World} (h : Reach a x) : x.Sound a := by
  apply h.invariant (Sound.cold a)
  rintro u v ⟨o,m⟩ inv
  obtain rfl := Option.some.inj m
  exact (inv.step _ _).sound

/-- The waiting predicates are local PCs or nonempty physical queues.
None requires enough credit, a free lock, fresh reads or a successful poll. -/
def waiting (x : World) (a : Input) : Site → Prop
  | .start s t => t < a.count s ∧ (x.tx s).packed t = false ∧ (x.tx s).prior a s t
  | .mark s t d => t ∈ a.tokens d s ∧ (x.tx s).packed t = true ∧
      ¬ ((x.tx s).lane d).board.covers (a.ticket d s t)
  | .submit d s => (x.wire d s).sent < a.total d s
  | .deliver d s => x.tails d s < (x.wire d s).sent
  | .apply d s => x.heads s d < (x.scan d).issued s
  | .scan d => (x.scan d).exited = false
  | .run d r => (x.ports d r).retired = false ∧ Forward.waiting (x.endp d r).owner = false
  | .waitCopy d r => Forward.waiting (x.endp d r).owner = true
  | .receive d r => (x.endp d r).copying = none ∧ (x.ports d r).done < a.rows d r
  | .finishRead d r => (x.endp d r).copying.isSome = true
  | .idle => False

end World

inductive Kind
  | instruction
  | transport
  | copy
  deriving DecidableEq, Repr

def Site.kind : Site → Kind
  | .deliver .. | .apply .. => .transport
  | .waitCopy .. | .finishRead .. => .copy
  | _ => .instruction

structure Run (a : Input) where
  state : Nat → World
  offer : Nat → Attempt
  origin : World.Reach a (state 0)
  step : ∀ i, World.tick a (offer i) (state i) = some (state (i+1))

namespace Run
variable {a : Input} (u : Run a)

def cut (i) := (u.state i).cut a
def site (i) := (u.offer i).site
def values (i) := (u.state i).values a (u.offer i)

theorem next (i) : u.state (i+1) = (u.state i).advance a (u.site i) (u.values i) :=
  (Option.some.inj (u.step i)).symm

theorem reached (i) : World.Reach a (u.state i) := by
  induction i with
  | zero => exact u.origin
  | succ i ih => exact ih.step ⟨_,u.step i⟩

theorem sound (i) : (u.state i).Sound a := World.valid (u.reached i)

theorem move (i) : World.Move a (u.state i) (u.state (i+1)) := by
  rw [u.next i]
  exact (u.sound i).step _ _

theorem valid (i) : Valid a (u.cut i) := (u.sound i).project
theorem mono (i) : Grows (u.cut i) (u.cut (i+1)) := (u.move i).grows
theorem settles : Fixed u.cut := stable u.valid u.mono

def FairKind (which : Kind) : Prop :=
  ∀ k, k.kind = which → Weak (fun i => (u.state i).waiting a k) (fun i => u.site i = k)

/-- Eventual coherence for a stable word, only on actual rereads. Does
not force any instruction to be attempted. In particular it neither
drains an old partial scan nor places a time bound on a retry. -/
def Visible : Prop :=
  ∀ w : Word, ∀ l, Fixed (fun i => w.value (u.cut i)) →
    Eventually (fun i => (u.state i).asks a l (u.site i) = some w →
       u.values i w l = w.value (u.cut i))

structure Fair : Prop where
  scheduled : u.FairKind .instruction
  visible : u.Visible
  delivery : u.FairKind .transport
  copies : u.FairKind .copy

theorem Fair.offered {u : Run a} (h : u.Fair) (k : Site) :
    Weak (fun i => (u.state i).waiting a k) (fun i => u.site i = k) := by
  cases e : k.kind with
  | instruction => exact h.scheduled k e
  | transport => exact h.delivery k e
  | copy => exact h.copies k e

theorem Visible.fresh {u : Run a} (h : u.Visible) :
    Eventually (fun i => u.values i = current (u.cut i)) := by
  let E (w : Word) (i : Nat) := ∀ l, u.values i w l = w.value (u.cut i)
  have each (w : Word) : Eventually (E w) := by
    refine Eventually.fin (fun l i => u.values i w l = w.value (u.cut i)) ?_
    intro l
    obtain ⟨n,seen⟩ := h w l (u.settles.of_eq (fun _ _ eq => congrArg (fun q => w.value q) eq))
    refine ⟨n,fun i hi => ?_⟩
    by_cases read : (u.state i).asks a l (u.site i) = some w
    · exact seen i hi read
    · simp only [values,World.values,cut,ite_eq_right
        (show (u.state i).asks a l (u.offer i).site ≠ some w from read)]
  have wires (d : D) (s : S) :=
    (each (.credit d s)).and ((each (.ready d s)).and (each (.published d s)))
  have rows (d : D) (r : R) :=
    (each (.nvlHead d r)).and ((each (.nvlTail d r)).and
      ((each (.retired d r)).and (Eventually.fin _ (fun s => each (.report d r s)))))
  obtain ⟨n,all⟩ := Eventually.fin _ (fun d =>
    (Eventually.fin _ (wires d)).and (Eventually.fin _ (rows d)))
  refine ⟨n,fun i hi => ?_⟩
  funext w l
  cases w with
  | credit d s => exact ((all i hi d).1 s).1 l
  | ready d s => exact ((all i hi d).1 s).2.1 l
  | published d s => exact ((all i hi d).1 s).2.2 l
  | nvlHead d r => exact ((all i hi d).2 r).1 l
  | nvlTail d r => exact ((all i hi d).2 r).2.1 l
  | retired d r => exact ((all i hi d).2 r).2.2.1 l
  | report d r s => exact ((all i hi d).2 r).2.2.2 s l

#assert_proof_axioms valid
#assert_proof_axioms settles
#assert_proof_axioms Visible.fresh
end Run
end Q1.Progress
