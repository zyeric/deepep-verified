import Repeated

/-! The finite local forwarder state is derived, not postulated. The
signed remaining counts and last report stores are recovered by N9's
source invariants. No bounded total shared by all inputs is used. -/
namespace Q1.Progress.Extra
open N9.ForwarderBatch (State Batch Phase Reached reached_invariant reached_nvl_bounds
  BatchBounds)

def tag : Phase → Fin 8
  | .outer => 0 | .nvlRoom => 1 | .poll => 2 | .loop _ => 3
  | .route _ => 4 | .waitCopy _ => 5 | .publish => 6 | .retired => 7

def batch : Phase → Batch
  | .loop b | .route b | .waitCopy b => b
  | _ => ⟨0,0,0,0⟩

theorem phaseExt {x y : Phase} (eq : tag x = tag y) (same : batch x = batch y) :
    x = y := by
  cases x <;> cases y <;> simp [tag,batch] at eq same ⊢ <;> assumption

variable {a : Input} {d : D} {r : R}

def height (a : Input) (d : D) := a.total d 0 + a.total d 1

theorem phaseBound {x : State} (valid : Reached (a.cfg d r) x) :
    let b := batch x.phase
    b.ordinal ≤ height a d ∧ b.limit ≤ height a d ∧ b.sent ≤ 2 := by
  have inv := reached_invariant valid
  have paid := (reached_nvl_bounds valid (a.formed d r).2.1).2
  have within {b : Batch} {k} (h : BatchBounds x b k) :
      b.ordinal ≤ height a d ∧ b.limit ≤ height a d := by
    have lo := h.cursor
    have hi := Nat.le_trans h.fromTail (inv.tailBound _)
    rw [Input.size] at hi
    unfold height
    rcases two b.source with first|second
    · rw [first] at hi; omega
    · rw [second] at hi; omega
  have check := inv.bounds
  unfold State.batchBounds at check
  dsimp only
  cases p : x.phase <;> rw [p] at paid check
  case loop b => exact ⟨(within check).1,(within check).2,paid.2.1⟩
  case route b => exact ⟨(within check).1,(within check).2,Nat.le_of_lt paid.2⟩
  case waitCopy b => exact ⟨(within check).1,(within check).2,paid.2.1⟩
  all_goals simp [batch]

theorem phaseColors {f : Nat → State} (v : ∀ i, Reached (a.cfg d r) (f i)) :
    Colors (fun i => (f i).phase) := by
  let p i := (f i).phase
  let b i := batch (p i)
  have s := Colors.fin (fun i => (b i).source)
  have k := Colors.nat (f := fun i => (b i).ordinal) (fun i => (phaseBound (v i)).1)
  have n := Colors.nat (f := fun i => (b i).limit) (fun i => (phaseBound (v i)).2.1)
  have sent := Colors.nat (f := fun i => (b i).sent) (fun i => (phaseBound (v i)).2.2)
  have localBatch : Colors b := by
    apply (s.pair (k.pair (n.pair sent))).ofEq
    intro i j eq
    cases e : b i <;> cases g : b j
    simp [e,g] at eq ⊢
    exact eq
  apply ((Colors.fin fun i => tag (p i)).pair localBatch).ofEq
  intro i j eq
  exact phaseExt (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem stateExt {x y : State} (vx : Reached (a.cfg d r) x) (vy : Reached (a.cfg d r) y)
    (phase : x.phase = y.phase) (report : x.rdmaHead = y.rdmaHead)
    (cache : x.rdmaTail = y.rdmaTail) (last : x.lastPoll = y.lastPoll)
    (head : x.nvlHead = y.nvlHead) (tail : x.nvlTail = y.nvlTail)
    (posted : x.nvlPublished = y.nvlPublished) (ret : x.retiredBit = y.retiredBit) : x = y := by
  have stores : x.lastBatchStore = y.lastBatchStore := by
    funext s
    rw [(reached_invariant vx).stores,(reached_invariant vy).stores,report]
  have rem : x.remaining = y.remaining := by
    funext s
    have old := (reached_invariant vx).balance s
    have new := (reached_invariant vy).balance s
    have eq : x.inspectedPrefix s = y.inspectedPrefix s := by
      simp only [State.inspectedPrefix,phase,report]
    rw [eq] at old
    omega
  cases x; cases y
  simp_all only

theorem ownerColors (u : Run a) (d r) : Colors (u.owner d r) := by
  let f := u.owner d r
  have endp (i) := (u.sound i).endp d r
  have run (i) : Reached (a.cfg d r) (f i) := (endp i).reached
  have tail : Colors (fun i => (f i).nvlTail) :=
    Colors.nat (fun i => Forward.tail_bound (run i))
  have head : Colors (fun i => (f i).nvlHead) :=
    Colors.nat (fun i => Nat.le_trans (endp i).cached <|
      Nat.le_trans ((endp i).bounds.limit.1) (Nat.le_trans (endp i).bounds.limit.2.1
        (endp i).bounds.limit.2.2))
  have cache : Colors (fun i => (f i).rdmaTail) :=
    Colors.twoCols fun s => Colors.nat (fun i =>
      Nat.le_trans ((endp i).within s) ((u.sound i).tailBound d s))
  have last := Colors.fin fun i => (f i).lastPoll
  apply ((Colors.fixed u.settles).pair <| (phaseColors run).pair <|
    cache.pair <| last.pair <| head.pair tail).ofEq
  intro i j eq
  have key := Prod.mk.inj eq
  have same : (u.state i).ports d r = (u.state j).ports d r :=
    congrArg (fun q => q.port d r) key.1
  obtain ⟨phase,calls⟩ := Prod.mk.inj key.2
  obtain ⟨sameCache,xs⟩ := Prod.mk.inj calls
  obtain ⟨poll,hs⟩ := Prod.mk.inj xs
  obtain ⟨hd,tl⟩ := Prod.mk.inj hs
  apply stateExt (run i) (run j) phase (congrArg Port.report same) sameCache poll hd tl _
    (congrArg Port.retired same)
  exact (endp i).equal.symm.trans ((congrArg Port.tail same).trans (endp j).equal)

#assert_proof_axioms phaseBound
#assert_proof_axioms ownerColors
end Q1.Progress.Extra
