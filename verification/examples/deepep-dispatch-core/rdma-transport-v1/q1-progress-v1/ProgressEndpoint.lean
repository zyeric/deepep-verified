import ProgressForward

namespace Q1.Progress
open CommVerify N9.ForwarderBatch
open N9.Batching (Ring Policy push pull)

structure Endpoint where
  owner : State
  window : Ring := N9.Batching.empty
  posted : Nat := 0
  copying : Option Nat := none

inductive PortOp
  | rest
  | run (head : Nat) (tail : S → Nat)
  | waitCopy
  | receive (tail : Nat)
  | finishRead

namespace Endpoint

def start (a : Input) (d : D) (r : R) : Endpoint := ⟨initial (a.cfg d r),N9.Batching.empty,0,none⟩

def port (x : Endpoint) : Port :=
  ⟨x.owner.rdmaHead,x.posted,x.owner.retiredBit,x.window.tail,x.window.done,x.window.head⟩

structure Sound (x : Endpoint) (a : Input) (d : D) (r : R) (pub : S → Nat) : Prop where
  history : ∃ frames, Run (a.cfg d r) x.owner frames ∧ CoherentAcquires frames
  within : ∀ s, x.owner.rdmaTail s ≤ pub s
  cached : x.owner.nvlHead ≤ x.window.head
  ring : Reachable (N9.Batching.Step (a.policy d r)) N9.Batching.empty x.window
  equal : x.window.tail = x.owner.nvlPublished
  posted : x.posted ≤ Forward.sum x.owner
  pending : x.owner.phase = .publish ↔ x.posted < Forward.sum x.owner
  receipt : ∀ n, x.copying = some n → x.window.done < n ∧ n ≤ x.window.tail

variable {a : Input} {d : D} {r : R} {pub next : S → Nat} {x y : Endpoint}

theorem Sound.initial (a d r pub) : (start a d r).Sound a d r pub :=
  ⟨⟨[],.initial,fun _ => .nil⟩,fun _ => Nat.zero_le _,Nat.le_refl _,.initial,rfl,
    Nat.le_refl _,by simp [start,Forward.sum,N9.ForwarderBatch.initial],by simp [start]⟩

theorem Sound.reached (v : x.Sound a d r pub) : Reached (a.cfg d r) x.owner := by
  obtain ⟨_,run,_⟩ := v.history
  exact run.reachable

theorem Sound.healthy (v : x.Sound a d r pub) : x.owner.cacheHealthy := by
  obtain ⟨_,run,ordered⟩ := v.history
  exact coherent_prefix_healthy run ordered

theorem Sound.advance (v : x.Sound a d r pub) (g : ∀ s, pub s ≤ next s) : x.Sound a d r next :=
  {v with within := fun s => Nat.le_trans (v.within s) (g s)}

theorem Sound.bound (v : x.Sound a d r pub) (s) : x.port.report s ≤ pub s :=
  Nat.le_trans (v.healthy s) (v.within s)

theorem Sound.bounds (v : x.Sound a d r pub) : x.port.Bounds a d r := by
  refine ⟨⟨_,v.ring,rfl,rfl,rfl⟩,v.posted,?_⟩
  intro flag
  obtain ⟨endTail,heads⟩ := Forward.retired v.reached flag
  have phase := (reached_invariant v.reached).retired.mp flag
  have no : ¬ x.posted < Forward.sum x.owner :=
    fun pending => by have bad := phase.symm.trans (v.pending.mpr pending); contradiction
  exact ⟨Nat.le_antisymm v.posted (Nat.le_of_not_gt no),v.equal.trans endTail,heads⟩

/-- Store input progress first. The following instruction increments the
NVL announcement count even if the batch selected no output rows. -/
def write (x : Endpoint) (p : Policy) (f : State) : Endpoint :=
  { x with
    owner := f
    posted := if x.owner.phase = .publish then Forward.sum x.owner else x.posted
    window := if x.owner.phase = .publish then
      push p x.window (x.owner.nvlTail - x.owner.nvlPublished) else x.window }

theorem Sound.write {f : State} {e : Event} (v : x.Sound a d r pub)
    (edge : Step (a.cfg d r) x.owner e f) (safe : e.nonRegressive x.owner)
    (within : ∀ s, f.rdmaTail s ≤ pub s) (ack : f.nvlHead ≤ x.window.head) :
    (x.write (a.policy d r) f).Sound a d r pub ∧ x.port.Grows (x.write (a.policy d r) f).port := by
  let p := a.policy d r
  let z := x.write p f
  have equal : z.window.tail = f.nvlPublished := by
    have old := v.equal
    have lo (h : x.owner.phase = .publish) := (Forward.pending v.reached h).2.1
    change (if x.owner.phase = .publish then
      push p x.window (x.owner.nvlTail - x.owner.nvlPublished) else x.window).tail = f.nvlPublished
    cases edge with
    | publish phase => simp [phase,push]; have := lo phase; omega
    | outer h _ | readNvlHead h _ _ | room h _ | poll h _ | inspect h _ | skip h _
    | copy h _ | waited h | report h _ | retire h _ => simp only [h,reduceCtorEq,ite_false]; exact old
  have ring : Reachable (N9.Batching.Step p) N9.Batching.empty z.window := by
    unfold z Endpoint.write
    dsimp only
    split
    · rename_i phase
      obtain ⟨room,lo,hi⟩ := Forward.pending v.reached phase
      have total := Forward.tail_bound v.reached
      have old := v.equal
      exact .step v.ring (.send v.cached (by omega) (by omega)
        (by change x.window.tail + _ ≤ a.rows d r; omega))
    · exact v.ring
  have inc : x.window.tail ≤ z.window.tail ∧ x.window.head = z.window.head ∧
      x.window.done = z.window.done := by
    unfold z Endpoint.write
    dsimp only
    split <;> simp [push]
  have inv := reached_invariant v.reached
  obtain ⟨grows,posted,pending⟩ := Forward.sealStep v.reached edge x.posted v.posted v.pending
  obtain ⟨_,run,ordered⟩ := v.history
  refine ⟨⟨⟨_,run.append edge,Forward.monotone_acquires run ordered safe _⟩,within,Nat.le_trans ack (Nat.le_of_eq inc.2.1),
      ring,equal,posted,pending,?_⟩,
    ⟨head_step_le inv edge,grows,?_,inc.1,Nat.le_of_eq inc.2.2,Nat.le_of_eq inc.2.1⟩⟩
  · intro n copy
    obtain ⟨done,tail⟩ := v.receipt n copy
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq inc.2.2.symm) done,Nat.le_trans tail inc.1⟩
  · intro stopped
    exact (no_step_after_retirement (inv.retired.mp stopped) edge).elim

def go (x : Endpoint) (a : Input) (d : D) (r : R) (pub : S → Nat) (h : Nat) (o : S → Nat) :=
  let head := min h x.window.head
  let tail := fun s => max (x.owner.rdmaTail s) (min (o s) (pub s))
  x.write (a.policy d r) (Forward.step (a.cfg d r) x.owner head tail)

def tick (x : Endpoint) (a : Input) (d : D) (r : R) (pub : S → Nat) : PortOp → Endpoint
  | .rest => x
  | .run head tail => if Forward.waiting x.owner || x.owner.retiredBit then x
      else x.go a d r pub head tail
  | .waitCopy => if Forward.waiting x.owner then x.go a d r pub 0 (fun _ => 0) else x
  | .receive tail =>
    let n := min tail x.window.tail
    if x.copying = none ∧ x.window.done < n then {x with copying := some n} else x
  | .finishRead =>
    match x.copying with
    | none => x
    | some n => {x with window := pull (a.policy d r) x.window n, copying := none}

def action (x : Endpoint) (a : Input) (d : D) (r : R) (pub : S → Nat) (h : Nat) (o : S → Nat) :=
  Forward.action (a.cfg d r) x.owner (min h x.window.head)
    (fun s => max (x.owner.rdmaTail s) (min (o s) (pub s)))

theorem Sound.emits (v : x.Sound a d r pub) (size : ∀ s, pub s ≤ a.total d s)
    (live : x.owner.phase ≠ .retired) (h : Nat) (o : S → Nat) :
    Step (a.cfg d r) x.owner (x.action a d r pub h o) (x.go a d r pub h o).owner ∧
      (x.action a d r pub h o).nonRegressive x.owner := by
  have win := N9.Batching.reachable (a.policy_valid d r) v.ring
  have ack := Nat.le_trans (Nat.min_le_right h x.window.head)
    (Nat.le_trans win.returned (Nat.le_trans win.observed (Nat.le_of_eq v.equal)))
  apply Forward.legal (cfg := a.cfg d r) (head := min h x.window.head)
    (tail := fun s => max (x.owner.rdmaTail s) (min (o s) (pub s))) live ack
  intro s
  rw [Input.size]
  exact ⟨Nat.le_max_left _ _,Nat.le_trans (Nat.max_le.mpr ⟨v.within _,Nat.min_le_right _ _⟩) (size s)⟩

theorem Sound.go (v : x.Sound a d r pub) (size : ∀ s, pub s ≤ a.total d s)
    (live : x.owner.phase ≠ .retired) (h : Nat) (o : S → Nat) :
    (x.go a d r pub h o).Sound a d r pub ∧ x.port.Grows (x.go a d r pub h o).port := by
  let tail := fun s => max (x.owner.rdmaTail s) (min (o s) (pub s))
  have le (s) : x.owner.rdmaTail s ≤ tail s := Nat.le_max_left _ _
  have hi (s) : tail s ≤ pub s := Nat.max_le.mpr ⟨v.within _,Nat.min_le_right _ _⟩
  obtain ⟨step,safe⟩ := v.emits size live h o
  exact v.write step safe (fun s => Nat.le_trans (Forward.cache_next _ _ _ le _) (hi s))
    (Forward.head_next v.cached (Nat.min_le_right _ _))

theorem unchanged (v : x.Sound a d r pub) : x.Sound a d r pub ∧ x.port.Grows x.port :=
  ⟨v,fun _ => Nat.le_refl _,Nat.le_refl _,id,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem Sound.pull (v : x.Sound a d r pub) {n} (req : x.copying = some n) :
    let y := {x with window := N9.Batching.pull (a.policy d r) x.window n,copying := none}
    y.Sound a d r pub ∧ x.port.Grows y.port ∧ x.window.done < y.window.done := by
  obtain ⟨done,limit⟩ := v.receipt _ req
  have hist := v.ring.step (.receive done limit)
  have m : x.window.head ≤ (N9.Batching.pull (a.policy d r) x.window n).head := by
    have old := (N9.Batching.reachable (a.policy_valid d r) v.ring).returned
    unfold N9.Batching.pull
    split <;> simp <;> omega
  have keep : (N9.Batching.pull (a.policy d r) x.window n).tail = x.window.tail := by
    unfold N9.Batching.pull; split <;> rfl
  have now : (N9.Batching.pull (a.policy d r) x.window n).done = n := by
    unfold N9.Batching.pull; split <;> rfl
  have more := Nat.lt_of_lt_of_eq done now.symm
  exact ⟨⟨v.history,v.within,Nat.le_trans v.cached m,hist,keep.trans v.equal,
    v.posted,v.pending,by simp⟩,
    ⟨fun _ => Nat.le_refl _,Nat.le_refl _,id,Nat.le_of_eq keep.symm,Nat.le_of_lt more,m⟩,more⟩

theorem Sound.step (v : x.Sound a d r pub) (size : ∀ s, pub s ≤ a.total d s) (op : PortOp) :
    (x.tick a d r pub op).Sound a d r pub ∧ x.port.Grows (x.tick a d r pub op).port := by
  cases op with
  | rest => exact unchanged v
  | run h o =>
    simp only [tick]
    split
    · exact unchanged v
    · rename_i enabled
      apply v.go size
      intro stop
      exact enabled (by simp [(reached_invariant v.reached).retired.mpr stop])
  | waitCopy =>
    simp only [tick]
    split
    · rename_i waiting
      apply v.go size
      intro stop
      simp [Forward.waiting,stop] at waiting
    · exact unchanged v
  | receive tail =>
    simp only [tick]
    split
    · rename_i grant
      refine ⟨{v with receipt := ?_},(unchanged v).2⟩
      intro n eq
      obtain rfl := Option.some.inj eq
      exact ⟨grant.2,Nat.min_le_right _ _⟩
    · exact unchanged v
  | finishRead =>
    simp only [tick]
    cases pending : x.copying with
    | none => exact unchanged v
    | some n => exact ⟨(v.pull pending).1,(v.pull pending).2.1⟩

#assert_proof_axioms Sound.emits
#assert_proof_axioms Sound.step
#assert_proof_axioms Sound.bounds
end Endpoint
end Q1.Progress
