import F2Prefix
import CommVerify.RingProtocol

namespace ForwardCredit
open CommVerify CommVerify.Readers CommVerify.Readers.Reuse

inductive Use where
  | metadata | copy | wait
  deriving DecidableEq, Repr

def View.frontier (v : View) : Use → Nat
  | .metadata => v.inspected
  | .copy => v.copied
  | .wait => v.safe

theorem View.lower (v : View) (k : Use) : v.safe ≤ v.frontier k := by
  cases k <;> simp [frontier,inspected,copied]

variable {n : Nat} {g : Spec n} {s t : State n} {frames : List (ForwardCredit.Frame n)}
  {r : Fin n} {q i : Nat} {w : Warp}

def Need (g : Spec n) (r : Fin n) (q : Nat) : Use → Prop
  | .metadata => True
  | .copy | .wait => (g.lane r).routed g.key.source q = true

/-- The ticket is absolute. The inspect label includes the actual mask
and residue. The copy slot belongs to NVL, not to the input ring. -/
def Occurred (g : Spec n) (r : Fin n) (q : Nat) (k : Use) (a : ForwardCredit.Frame n) :=
  (a.before.atRow g r).safe = q ∧
  match k with
  | .metadata => a.action = .reader r (.inspect g.key.source q (q % g.cap)
      ((g.lane r).mask g.key.source q))
  | .copy => (a.before.atRow g r).phase = .routed ∧
      ∃ slot, a.action = .reader r (.copyToNvl g.key.source q slot)
  | .wait => (a.before.atRow g r).phase = .pending ∧
      a.action = .reader r (.fullWait g.key.source q)

def accesses (g : Spec n) : Accesses (State n) (Action n) (Fin n) Use :=
  ⟨Need g,Occurred g,fun s r k => (s.atRow g r).frontier k⟩

private theorem cross {v u : View} {e : N9.ForwarderBatch.Event} {k : Use}
    (valid : Valid g) (edge : Change (g.lane r) g.key.source v e u)
    (need : Need g r q k) (lo : v.frontier k ≤ q) (hi : q < u.frontier k) :
    v.safe = q ∧
    match k with
    | .metadata => e = .inspect g.key.source q (q % g.cap) ((g.lane r).mask g.key.source q)
    | .copy => v.phase = .routed ∧ ∃ slot, e = .copyToNvl g.key.source q slot
    | .wait => v.phase = .pending ∧ e = .fullWait g.key.source q := by
  cases edge with
  | same => omega
  | inspect ph | wait ph | copy ph =>
    cases k <;> simp [View.frontier,View.inspected,View.copied,ph] at lo hi <;> try omega
    all_goals
      have eq : v.safe = q := by omega
      simp [eq,ph,valid.ring]
  | skip ph off =>
    cases k <;> simp [View.frontier,View.inspected,View.copied,ph] at lo hi <;> try omega
    all_goals
      have eq : q = v.safe := by omega
      simp [Need,eq,off] at need
  | report | retire =>
    cases k <;> simp [View.frontier,View.inspected,View.copied] at lo hi <;> omega

theorem binding (valid : Valid g) : Binding (accesses g) (Step g) (initial g) := by
  refine ⟨fun r k => ?_,?_⟩
  · cases k <;> rfl
  intro s op t r q k run edge need lo hi
  change (s.atRow g r).frontier k ≤ q at lo
  change q < (t.atRow g r).frontier k at hi
  cases edge with
  | @reader j e u localEdge _ =>
    by_cases eq : r = j
    · subst j
      have after : q < (view g.key.source u).frontier k := by
        simpa [State.atRow, State.forward] using hi
      have projected := project (valid.well r) ((invariant valid run).localRun r)
        localEdge g.key.source
      obtain ⟨ticket,fact⟩ := cross valid projected need lo after
      refine ⟨ticket,?_⟩
      cases k with
      | metadata => exact congrArg (Action.reader r) fact
      | copy =>
        obtain ⟨p,j,a⟩ := fact
        exact ⟨p,j,congrArg (Action.reader r) a⟩
      | wait => exact ⟨fact.1,congrArg (Action.reader r) fact.2⟩
    · have same : (s.forward g j u).atRow g r = s.atRow g r := by
        simp [State.atRow,State.forward,eq]
      rw [same] at hi
      omega
  | _ => exact False.elim (Nat.not_lt_of_ge lo hi)

/-- Existing installation and absence of any *later* same-slot
installation at this prefix. The model does not identify data by value. -/
def Current (g : Spec n) (s : State n) (q : Nat) :=
  s.installed q = true ∧
    ∀ j, q < j → q % g.cap = j % g.cap → s.installed j = false

theorem current (inv : Invariant g s) (unsent : s.applied ≤ q)
    (published : q < s.published) : Current g s q := by
  refine ⟨inv.continuous q (Nat.lt_of_lt_of_le published inv.posted),?_⟩
  intro j old slot
  apply Bool.eq_false_iff.mpr
  intro written
  have lim := (inv.physical j written).2
  have pos : 0 < g.cap := by omega
  have := previousAtSlot_lt_credit (observed := s.applied) old slot (by omega)
  omega

/-- Every identified use before the eventual grant observes a live
generation. This is a control lifetime fact, not a memory RF claim. -/
theorem present (valid : Valid g) (run : Run g s frames) (j : Fin frames.length)
    {k : Use} (seen : Occurred g r q k (frames.get j)) :
    Current g (frames.get j).before q := by
  have inv := invariant valid (run.before_at j).reachable
  obtain ⟨ap,iss,lo,_,hi,_⟩ := inv.bounds r
  obtain ⟨ticket,event⟩ := seen
  apply current inv (by omega)
  cases k with
  | metadata =>
    have edge := run.edge_at j
    rw [event] at edge
    generalize (frames.get j).after = t at edge
    cases edge with
    | reader step supply =>
      generalize link : N9.ForwarderBatch.Event.inspect _ _ _ _ = e at step
      cases step with
      | @inspect b h inside =>
        obtain ⟨col,ord,_,_⟩ := N9.ForwarderBatch.Event.inspect.inj link
        have bd : N9.ForwarderBatch.BatchBounds ((frames.get j).before.lane r) b 0 := by
          simpa only [N9.ForwarderBatch.State.batchBounds,h] using
            (N9.ForwarderBatch.reached_invariant (inv.localRun r)).bounds
        have tail := (inv.supply r).1
        rw [col] at tail
        rw [ord]
        exact Nat.lt_of_lt_of_le inside (Nat.le_trans bd.fromTail tail)
      | _ => contradiction
  | copy | wait =>
    have ph := event.1
    rw [View.inspected,ph] at hi
    simp only [reduceCtorEq,↓reduceIte] at hi
    omega

def Finished (g : Spec n) (frames : List (ForwardCredit.Frame n)) (q : Nat) :=
  ∀ r k, Need g r q k → ∃ j : Fin frames.length,
    Occurred g r q k (frames.get j) ∧ Current g (frames.get j).before q

theorem rowBefore (valid : Valid g) (run : Run g s frames)
    (lt : q < (s.atRow g r).safe) (k : Use) (need : Need g r q k) :
    ∃ j : Fin frames.length, Occurred g r q k (frames.get j) ∧ Current g (frames.get j).before q := by
  obtain ⟨j,found⟩ := (binding valid).find run (reader:=r) (old:=q) (kind:=k) need
    (Nat.lt_of_lt_of_le lt (View.lower _ _))
  exact ⟨j,found,present valid run j found⟩

theorem grant (valid : Valid g) (run : Run g s frames) (write : Step g s (.land w i) t) :
    RingProtocol.Grant g.cap i (s.observed w) (Finished g frames) := by
  cases write with
  | land _ _ room =>
    have inv := invariant valid run.reachable
    refine ⟨room,fun q _ seen r k need => rowBefore valid run ?_ k need⟩
    obtain ⟨app,iss,rep,_⟩ := inv.bounds r
    have := inv.cached w
    omega

theorem overwrite (valid : Valid g) (run : Run g s frames) (write : Step g s (.land w i) t)
    (old : q < i) (slot : q % g.cap = i % g.cap) :
    q < s.observed w ∧ Finished g frames q ∧ t.installed i = true := by
  obtain ⟨lt,past⟩ := (grant valid run write).retire old slot
  refine ⟨lt,past,?_⟩
  cases write
  simp

/-- Indexed chronological order is recovered from the actual steps,
including the inspection, copy and matching wait of a hit. -/
theorem ordered (valid : Valid g) (run : Run g s frames) (lt : q < (s.atRow g r).safe)
    (hit : (g.lane r).routed g.key.source q = true) :
    ∃ a b c : Fin frames.length, a.val < b.val ∧ b.val < c.val ∧
      Occurred g r q .metadata (frames.get a) ∧ Occurred g r q .copy (frames.get b) ∧
      Occurred g r q .wait (frames.get c) := by
  obtain ⟨c,wait,_⟩ := rowBefore valid run lt .wait hit
  have copied : q < ((frames.get c).before.atRow g r).copied := by
    rw [View.copied,wait.2.1,wait.1]; simp
  obtain ⟨b,bc,copy⟩ := (binding valid).find_before run c
    (reader:=r) (old:=q) (kind:=.copy) hit copied
  change Occurred g r q .copy (frames.get b) at copy
  have inspected : q < ((frames.get b).before.atRow g r).inspected := by
    rw [View.inspected,copy.2.1,copy.1]; simp
  obtain ⟨a,ab,mask⟩ := (binding valid).find_before run b
    (reader:=r) (old:=q) (kind:=.metadata) trivial inspected
  exact ⟨a,b,c,ab,bc,mask,copy,wait⟩

#assert_proof_axioms binding
#assert_proof_axioms grant
#assert_proof_axioms overwrite
#assert_proof_axioms ordered
end ForwardCredit
