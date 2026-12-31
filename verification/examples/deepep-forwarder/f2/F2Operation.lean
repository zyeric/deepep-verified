import F2Supply

/-! The operation ordinal counts hits across both sources. Recover
the exact issue associated with a wait directly from the local phase,
even when other rows or senders act between the two frames. -/
namespace ForwardCredit
open CommVerify
open N9.ForwarderBatch (Batch Event Source)

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {r : Fin n} {q : Nat} {a b : Fin fs.length} {op : Action n}

def ordinal (fs : List (Frame n)) (r : Fin n) (a : Fin fs.length) :=
  ((fs.get a).before.lane r).nvlTail

structure Matched (g : Spec n) (fs : List (Frame n)) (r : Fin n) (q : Nat)
    (a b : Fin fs.length) : Prop where
  earlier : a.val < b.val
  issue : (fs.get a).action = .reader r (.copyToNvl g.key.source q
    (ordinal fs r a % (g.lane r).nvlCapacity))
  wait : Named g r q .wait (fs.get b).action
  same : (fs.get a).after.lane r = (fs.get b).before.lane r
  advanced : ordinal fs r b = ordinal fs r a + 1

private theorem atWait {src : Source} (step : Step g s (.reader r (.fullWait src q)) t) :
    ∃ k, (s.lane r).phase = .waitCopy k ∧ k.source = src ∧ k.ordinal = q := by
  cases step with
  | reader edge _ =>
    generalize eq : Event.fullWait _ _ = ev at edge
    cases edge with
    | waited ph =>
      obtain ⟨col,i⟩ := Event.fullWait.inj eq
      exact ⟨_,ph,col.symm,i.symm⟩
    | _ => contradiction

private theorem atCopy (step : Step g s op t) (changed : s.lane r ≠ t.lane r)
    {k : Batch} (after : (t.lane r).phase = .waitCopy k) :
    op = .reader r (.copyToNvl k.source k.ordinal ((s.lane r).nvlTail % (g.lane r).nvlCapacity)) ∧
      (t.lane r).nvlTail = (s.lane r).nvlTail + 1 := by
  cases step with
  | @reader j e u edge _ =>
    by_cases eq : r = j
    · subst j
      simp only [State.forward,Completion.bind_same] at after ⊢
      cases edge with
      | copy =>
        simp only [N9.ForwarderBatch.State.selected,
          N9.ForwarderBatch.Phase.waitCopy.injEq] at after
        subst k; exact ⟨rfl,rfl⟩
      | readNvlHead ph _ _ => simp [ph] at after
      | poll =>
        simp only [N9.ForwarderBatch.State.polled] at after
        split at after <;> contradiction
      | _ => contradiction
    exact False.elim (changed (by simp [State.forward,eq]))
  | _ => exact False.elim (changed rfl)

/-- Relabel just the lookup key for a local operation. This does not
supply a run, a published input, or a valid image for the other source. -/
def atSource (g : Spec n) (src : Source) :=
  {g with key := {g.key with source := src}}

theorem operationAt (run : Run g s fs) {src : Source}
    (wait : (fs.get b).action = .reader r (.fullWait src q)) :
    ∃ a, Matched (atSource g src) fs r q a b := by
  have edge := run.edge_at b
  rw [wait] at edge
  obtain ⟨k,ph,col,num⟩ := atWait edge
  have fresh : (initial g).lane r ≠ (fs.get b).before.lane r := by
    intro eq
    rw [←eq] at ph
    contradiction
  have prior := run.before_at b
  obtain ⟨i,lo,hi⟩ := firstCross prior (fun z => z.lane r = (fs.get b).before.lane r) fresh rfl
  have no : ((fs.take b.val).get i).before.lane r ≠ ((fs.take b.val).get i).after.lane r :=
    fun eq => lo (eq.trans hi)
  obtain ⟨act,inc⟩ := atCopy (prior.edge_at i) no (by rw [hi]; exact ph)
  rw [col,num] at act
  rw [Cut.frame] at hi act inc
  exact ⟨Cut.lift b i,Cut.prior i,act,wait,hi,by rw [ordinal,ordinal,←hi,inc]⟩

theorem operation (run : Run g s fs) (wait : Named g r q .wait (fs.get b).action) :
    ∃ a, Matched g fs r q a b :=
  operationAt run (b:=b) (r:=r) (src:=g.key.source) (q:=q) wait

theorem Matched.dense (valid : Valid g) (run : Run g s fs) (m : Matched g fs r q a b) :
    let row := (fs.get a).before.lane r
    ordinal fs r a = Nvl.count (g.lane r) 0 row + Nvl.count (g.lane r) 1 row ∧
    (g.lane r).routed g.key.source q = true ∧ Current g (fs.get a).before q := by
  have prior := (run.before_at a).reachable
  have named : Named g r q .copy (fs.get a).action := ⟨_,m.issue⟩
  exact ⟨Nvl.total (valid.well r) ((invariant valid prior).localRun r),
    (actionChange valid prior (run.edge_at a) named).1,
    present valid run a ((exactUse valid run a).mp named)⟩

theorem Matched.only (valid : Valid g) (run : Run g s fs) {c d : Fin fs.length}
    (one : Matched g fs r q a b) (two : Matched g fs r q c d) : a = c ∧ b = d :=
  ⟨unique valid run (r:=r) (q:=q) (k:=.copy) ⟨_,one.issue⟩ ⟨_,two.issue⟩,
    unique valid run one.wait two.wait⟩

#assert_proof_axioms operationAt
#assert_proof_axioms operation
#assert_proof_axioms Matched.dense
#assert_proof_axioms Matched.only
end ForwardCredit
