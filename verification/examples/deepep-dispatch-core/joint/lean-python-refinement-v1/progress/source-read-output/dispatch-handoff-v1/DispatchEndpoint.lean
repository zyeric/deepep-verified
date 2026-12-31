import DispatchExtend
import CoordinatorWitness

namespace N9.Handoff.EndPoint
open JointReceiver JointSender.Composition
open CoordinatorWindow

-- Executable predicate on one *actual joint replay state*. Check the
-- four link heads separately; credit often lags in just one column.
def Accept (s : State) : Prop :=
  (∀ d i, 4 ≤ (s.delivery.links d i).head ∧ (s.delivery.links d i).head ≤ 8 ∧
    (s.delivery.links d i).published = 8) ∧
  ∀ d r, let l := s.delivery.joint.lanes d r
         l.forwarder.retired = true ∧
         (∀ i, l.forwarder.reported.get i = 8) ∧
         l.forwarder.pipe.published = rows r ∧
         l.receiver.head = rows r ∧ l.receiver.lastReads.length = rows r ∧
         l.receiver.ready = true

instance (s : State) : Decidable (Accept s) := by unfold Accept; infer_instance

-- The canonical model has no separate final vote or in-flight credit.
-- Choose an exited coordinator, and no pending credit, for this extension.
def endpoint (s : State) : Cut :=
  { CoordinatorWindow.Witness.finished 8 with links := fun d i =>
      let h := (s.delivery.links d i).head
      ⟨8,8,h,h⟩ }

theorem projection {s : State} (ok : Accept s) :
    Bounds CoordinatorWindow.Witness.policies (endpoint s) ∧ Mapped (endpoint s) ∧
    (∀ a, ¬ Ready (endpoint s) a) := by
  have v := CoordinatorWindow.Witness.finalValid (h:=8) (by decide) (by decide)
  refine ⟨⟨v.valid,v.length,v.history,fun _ _ => Nat.le_refl _,?_,v.ready,v.total,?_,
    v.inspected,v.stopped⟩,?_,?_⟩
  · intro d i
    have := (ok.1 d i).1
    change 8 ≤ (s.delivery.links d i).head + 4
    omega
  · exact fun d _ i => (ok.1 d i).2.1
  · intro d r
    obtain ⟨_,_,last,_,_,_,_,_,run,ended⟩ := CoordinatorWindow.Witness.stages d r
    have done := retiredTail run ended
    exact ⟨last,_,run,((ForwarderBatch.reached_invariant run.reachable).retired.mpr ended).symm,
      funext fun i => (done.2 i).symm,done.1.symm⟩
  · intro a
    cases a <;> simp [Ready,endpoint,CoordinatorWindow.Witness.finished,
      CoordinatorWindow.Witness.drained]

-- Extend each joint endpoint with compatible queue witnesses. The old
-- model's symbolic output and the byte-level result agree row for row.
theorem glue {s : State} (reach : Reached s) (ok : Accept s)
    (src : Handoff.Source) (strong : Bool) :
    ∃ a : Joint.CutMap src (endpoint s), a.s = s ∧
      ∀ d r, let ops := (a.queues d r).stores d r
             let l := s.delivery.joint.lanes d r
             Queue.Result src d r (fun pos => ops.reverse.lookup pos) ∧
             ∀ pos, ops.reverse.lookup pos =
               (l.receiver.output[pos]?.join).map (expected src (rankOf d r)) := by
  have len d r := drained reach (ok.2 d r).1
  have ex d r := Handoff.Witness.compatible src d r _ (len d r) strong
  let qs := fun d r => Classical.choose (ex d r)
  have size d r := (len d r).trans (Joint.total d r)
  let a : Joint.CutMap src (endpoint s) :=
    ⟨s,reach,qs,fun d r => (Classical.choose_spec (ex d r)).1.trans (size d r),
      fun d r => (Classical.choose_spec (ex d r)).2.trans (size d r),
      fun d r => (ok.2 d r).1,fun d r => (ok.2 d r).2.1,fun _ _ => rfl,
      fun d i => (ok.1 d i).2.2⟩
  obtain ⟨bounds,mapped,idle⟩ := projection ok
  have all := Joint.silent a bounds mapped idle
    (fun d r pos => ((a.queues d r).stores d r).reverse.lookup pos) (fun _ _ _ => rfl)
  refine ⟨a,rfl,?_⟩
  intro d r
  refine ⟨(all d r).2,?_⟩
  intro pos
  have ready := (State.all_ready_outputs reach d r (ok.2 d r).2.2.2.2.2).1
  refine ((all d r).2.1 pos).trans ?_
  rw [ready,List.getElem?_map]
  unfold wanted
  cases (orderedOutput (Fixture.config d r).wanted)[pos]? <;> rfl

#assert_proof_axioms projection
#assert_proof_axioms glue
end N9.Handoff.EndPoint
