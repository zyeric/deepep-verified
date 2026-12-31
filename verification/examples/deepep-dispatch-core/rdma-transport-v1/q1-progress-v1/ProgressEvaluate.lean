import ProgressLayout

/-! Eager storage for the executable client only. Prove equality back
to the functional model at every clock tick before doing any evaluation. -/
namespace Q1.Progress.Evaluate
open N9.ForwarderBatch (State)

/-- Store a completed array behind a field. This evaluation boundary
also matters for nested tables such as d ↦ (r ↦ endpoint). -/
structure Frozen (n : Nat) (α : Type) where
  get : Fin n → α

@[noinline] def save {n} {α : Type} (f : Fin n → α) : Frozen n α :=
  let entries := Vector.ofFn f
  ⟨fun i => entries[i.val]⟩

@[simp] theorem save_eq {n} {α : Type} (f : Fin n → α) : (save f).get = f := by
  funext i
  exact Vector.getElem_ofFn i.isLt

structure Grid (m n : Nat) (α : Type) where
  get : Fin m → Fin n → α

@[noinline] def grid {m n} {α : Type} (f : Fin m → Fin n → α) : Grid m n α :=
  let entries := Vector.ofFn (fun i => Vector.ofFn (f i))
  ⟨fun i j => entries[i.val][j.val]⟩

@[simp] theorem grid_eq {m n} {α : Type} (f : Fin m → Fin n → α) : (grid f).get = f := by
  funext i j
  simp [grid]

def pack (a : Input) (x : Tx) (s : S) : Tx :=
  let seen := Vector.ofFn (fun i : Fin (a.count s) => x.packed i.val)
  { packed := fun i => if h : i < a.count s then seen[i] else false
    lane := (save x.lane).get
    cache := (grid x.cache).get }

theorem pack_eq {x : Tx} {a : Input} {s h} (ok : x.Sound a s h) : pack a x s = x := by
  have eq : (fun i => if _ : i < a.count s then x.packed i else false) = x.packed := by
    funext i
    split
    · rfl
    · rename_i invalid
      exact Eq.symm (Bool.eq_false_iff.mpr fun yes => invalid (ok.admitted i yes).1)
  simp only [pack,save_eq,grid_eq,Vector.getElem_ofFn,eq]

def owner (f : State) : State :=
  {f with
    remaining := (save f.remaining).get
    rdmaHead := (save f.rdmaHead).get
    rdmaTail := (save f.rdmaTail).get
    lastBatchStore := (save f.lastBatchStore).get}

def scan (b : Scanner) : Scanner :=
  {b with
    issued := (save b.issued).get
    flags := match b.flags with
      | none => none
      | some f => some (save f).get
    sample := (save b.sample).get}

@[simp] theorem owner_eq (f : State) : owner f = f := by simp [owner]
@[simp] theorem scan_eq (b : Scanner) : scan b = b := by
  obtain ⟨_,_,_,f,_⟩ := b
  cases f <;> simp [scan]

/-- Compute only the changed component of advance. All choices still go
through the original transition including its enabled/disabled checks. -/
def changesTx (s : S) : Site → Bool
  | .start t _ | .mark t _ _ => decide (t = s)
  | _ => false

def changesWire (d : D) (s : S) : Site → Bool
  | .submit e t | .deliver e t | .apply e t => decide (e = d ∧ t = s)
  | .scan e => decide (e = d)
  | _ => false

def changesEnd (d : D) (r : R) : Site → Bool
  | .run e t | .waitCopy e t | .receive e t | .finishRead e t => decide (e = d ∧ t = r)
  | _ => false

def advance (a : Input) (x : World) (k : Site) (read : Values) : World :=
  let y := x.advance a k read
  { tx := (save fun s => if changesTx s k then pack a (y.tx s) s else x.tx s).get
    wire := (grid fun d s => if changesWire d s k then y.wire d s else x.wire d s).get
    endp := (grid fun d r =>
      if changesEnd d r k then {y.endp d r with owner := owner (y.endp d r).owner}
      else x.endp d r).get
    scan := (save fun d => if k = .scan d then scan (y.scan d) else x.scan d).get }

theorem advance_eq {a : Input} {x : World} {k : Site} {read : Values}
    (ok : (x.advance a k read).Sound a) :
    advance a x k read = x.advance a k read := by
  let y := x.advance a k read
  have tx (s) : (if changesTx s k then pack a (y.tx s) s else x.tx s) = y.tx s := by
    split
    · exact pack_eq (ok.tx _)
    · rename_i off
      cases k <;> simp [changesTx] at off <;> simp [y,World.advance,Site.tx,Tx.attempt, *]
  have wire (d s) : (if changesWire d s k then y.wire d s else x.wire d s) = y.wire d s := by
    split
    · rfl
    · rename_i off
      cases k <;> simp only [changesWire,decide_eq_true_eq] at off <;>
        simp [y,World.advance,Site.wire,Wire.attempt,Wire.credit, *]
  have endp (d r) : (if changesEnd d r k then {y.endp d r with owner := owner (y.endp d r).owner}
      else x.endp d r) = y.endp d r := by
    split
    · simp
    · rename_i off
      cases k <;> simp only [changesEnd,decide_eq_true_eq] at off <;> simp [y,World.advance,Site.port,Endpoint.tick, *]
  have scan' (d) : (if k = .scan d then scan (y.scan d) else x.scan d) = y.scan d := by
    split
    · exact scan_eq _
    · rename_i no; simp [y,World.advance,no]
  dsimp only [y] at tx wire endp scan'
  unfold advance; dsimp only
  simp only [save_eq,grid_eq,tx,wire,endp,scan']

def sample (a : Input) (x : World) (n : Nat) : World :=
  let order := roster a
  (List.range n).foldl (fun y i =>
    advance a y (cycle order .idle i) (current (y.cut a))) x

theorem sample_eq {a : Input} {x : World} (hx : World.Reach a x) (n : Nat) :
    sample a x n = (roundRun hx).state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let u := roundRun hx
    have next : u.state (n+1) = (u.state n).advance a (cycle (roster a) .idle n)
        (current (u.cut n)) := by
      rw [u.next,show u.values n = current (u.cut n) from World.latestValues _ _ _]
      rfl
    rw [sample,List.range_succ,List.foldl_append]
    change advance a (sample a x n) (cycle (roster a) .idle n) (current ((sample a x n).cut a)) = u.state (n+1)
    unfold Run.cut at next
    rw [ih]
    exact (advance_eq (next ▸ u.sound (n+1))).trans next.symm

theorem replays {a : Input} {x : World} (hx : World.Reach a x) (n) :
    CommVerify.replay (World.tick a) ((List.range n).map (roundRun hx).offer) x =
      some (sample a x n) := by
  rw [sample_eq hx]
  exact (roundRun hx).path n

/-- A direct decision procedure for the same terminal conjunction. -/
instance (a : Input) (q : Cut) : Decidable (Complete a q) := by
  let p := (∀ s, q.joined s = true) ∧
    (∀ d s, (q.link d s).ready = a.total d s ∧ (q.link d s).sent = a.total d s ∧
      (q.link d s).published = a.total d s ∧ (q.link d s).applied = (q.link d s).issued ∧
      a.total d s ≤ (q.link d s).applied + 4) ∧
    (∀ d r s, (q.port d r).report s = a.total d s) ∧
    (∀ d r, (q.port d r).postedInputs = (q.port d r).seen) ∧
    (∀ d r, (q.port d r).retired = true) ∧ (∀ d, q.exited d = true) ∧
    ∀ d r, (q.port d r).tail = a.rows d r ∧
      (q.port d r).done = a.rows d r ∧ (q.port d r).head = a.rows d r
  have dec : Decidable p := by unfold p; infer_instance
  exact decidable_of_iff p ⟨by rintro ⟨j,l,r,p,t,e,w⟩; exact ⟨j,l,r,p,t,e,w⟩,
    fun h => ⟨h.joined,h.links,h.reports,h.posted,h.retired,h.exited,h.windows⟩⟩

structure Probe where
  attempts : Nat
  world : World

def Probe.done (p : Probe) (a : Input) :=
  (p.world.scan 0).exited && (p.world.scan 1).exited && decide (Complete a (p.world.cut a))

theorem Probe.done_iff (p : Probe) (a : Input) :
    p.done a = true ↔ Complete a (p.world.cut a) := by
  simp only [done,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨⟨h.exited 0,h.exited 1⟩,h⟩⟩

def loop (a : Input) (order : List Site) (p : Probe) : Nat → Probe
  | 0 => p
  | n+1 =>
    if p.done a then p else
      loop a order ⟨p.attempts+1,advance a p.world (cycle order .idle p.attempts)
        (current (p.world.cut a))⟩ n

def probe (a : Input) (x : World) (fuel : Nat) : Probe :=
  loop a (roster a) ⟨0,x⟩ fuel

theorem loop_eq {a : Input} {x : World} (hx : World.Reach a x) (fuel : Nat)
    (p : Probe) (start : p.world = (roundRun hx).state p.attempts) :
    let q := loop a (roster a) p fuel
    q.attempts ≤ p.attempts + fuel ∧ q.world = (roundRun hx).state q.attempts ∧
      (q.attempts < p.attempts + fuel → Complete a (q.world.cut a)) := by
  induction fuel generalizing p with
  | zero => exact ⟨Nat.le_refl _,start,by intro h; exact (Nat.lt_irrefl _ h).elim⟩
  | succ n ih =>
    simp only [loop]
    split
    · rename_i done
      exact ⟨Nat.le_add_right _ _,start,fun _ => (p.done_iff a).mp done⟩
    · rw [show p.attempts + (n + 1) = (p.attempts + 1) + n by omega]
      apply ih
      let u := roundRun hx
      change advance a p.world _ (current (p.world.cut a)) = u.state (p.attempts+1)
      rw [start,u.next,show u.values p.attempts = current (u.cut p.attempts)
        from World.latestValues _ _ _]
      exact advance_eq ((u.sound p.attempts).step _ _).sound

theorem probe_eq {a : Input} {x : World} (hx : World.Reach a x) (fuel : Nat) :
    let p := probe a x fuel
    p.attempts ≤ fuel ∧ p.world = (roundRun hx).state p.attempts ∧
      (p.attempts < fuel → Complete a (p.world.cut a)) := by
  simpa only [probe, Nat.zero_add] using loop_eq hx fuel ⟨0,x⟩ rfl

theorem probe_replays {a : Input} {x : World} (hx : World.Reach a x) (fuel) :
    let p := probe a x fuel
    CommVerify.replay (World.tick a) ((List.range p.attempts).map (roundRun hx).offer) x =
      some p.world ∧ (p.done a = true ↔ Complete a (p.world.cut a)) := by
  let p := probe a x fuel
  refine ⟨?_,p.done_iff a⟩
  exact ((roundRun hx).path p.attempts).trans (congrArg some (probe_eq hx fuel).2.1.symm)

structure Result where
  name : String
  channel : Nat
  raw : List Nat
  total : List Nat
  rows : List Nat
  issued : List Nat
  applied : List Nat
  returned : List Nat
  attempts : Nat
  fuel : Nat
  complete : Bool
  deriving Lean.ToJson

/-- Source-major link order, then destination. Receiver lists are
destination-major, then logical reader. No reference trace is read. -/
def evaluate (name : String) (program : Launch) (c : D) (fuel : Nat) : Result :=
  let a := program.slice c
  let p := probe a (World.initial a) fuel
  let q := p.world.cut a
  let links (f : D → S → Nat) := (List.finRange 2).flatMap fun s =>
    (List.finRange 2).map fun d => f d s
  let windows (f : D → R → Nat) := (List.finRange 2).flatMap fun d =>
    (List.finRange 8).map fun r => f d r
  ⟨name,c.val,(List.finRange 2).map a.count,links a.total,windows a.rows,
    links (fun d s => (q.link d s).issued),links (fun d s => (q.link d s).applied),
    windows (fun d r => (q.port d r).head),p.attempts,fuel,p.done a⟩

#assert_proof_axioms probe_replays
#assert_proof_axioms sample_eq
#assert_proof_axioms replays
end Q1.Progress.Evaluate
