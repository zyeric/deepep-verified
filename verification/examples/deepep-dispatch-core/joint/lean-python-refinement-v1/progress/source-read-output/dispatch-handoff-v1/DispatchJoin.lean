import DispatchHandoff
import CoordinatorService

namespace N9.Handoff
open JointReceiver JointSender.Composition
namespace Joint

open CoordinatorWindow

-- No retirement, completion or per-source ordering premise. These
-- relations identify the same cut and the same receiver in both views.
structure CutMap (src : Source) (q : Cut) where
  s : State
  reachable : Reached s
  queues : ∀ d r, Queue src (Handoff.selected s d r)
  done : ∀ d r, (queues d r).d.used = (q.windows d r).done
  issued : ∀ d r, (queues d r).d.t.limit = (q.windows d r).tail
  saved : ∀ d r, (s.delivery.joint.lanes d r).forwarder.retired = q.retired d r
  reports : ∀ d r i, (s.delivery.joint.lanes d r).forwarder.reported.get i = q.reports d r i
  credit : ∀ d i, (s.delivery.links d i).head = (q.links d i).applied
  released : ∀ d i, (s.delivery.links d i).published = (q.links d i).published

theorem total (d : Fin 2) (r : Fin 8) :
    (orderedOutput (wanted d r)).length = rows r := by decide +revert

abbrev Snapshot := Fin 2 → Fin 8 → Nat → Option Row

theorem complete {src : Source} {q : Cut} (a : CutMap src q)
    (finished : Complete q) (out : Snapshot)
    (joined : ∀ d r, Queue.Observed (out d r) ((a.queues d r).stores d r)) :
    ∀ d r, (((a.queues d r).stores d r).map Prod.fst).Nodup ∧
      Queue.Result src d r (out d r) := by
  have retired d r := (a.saved d r).trans (finished.retired d r)
  apply normalDispatch a.reachable src a.queues retired _ out joined
  intro d r
  rw [a.done,(finished.windows d r).2.1, drained a.reachable (retired d r),total]

-- At any stable cut, unfinished output implies an enabled service.
theorem silent {src : Source} {p : Policies} {q : Cut} (a : CutMap src q)
    (bounds : Bounds p q) (mapped : Mapped q) (idle : ∀ op, ¬ Ready q op)
    (out : Snapshot) (joined : ∀ d r, Queue.Observed (out d r) ((a.queues d r).stores d r)) :
    ∀ d r, (((a.queues d r).stores d r).map Prod.fst).Nodup ∧
      Queue.Result src d r (out d r) :=
  complete a (noStall (fromOwners bounds mapped) idle) out joined

-- A completed control prefix is not a host-visible payload barrier.
-- Quantify over later cuts at which readback really is available.
theorem eventual {src : Source} {p : Policies} {stream : Nat → Cut}
    (bounds : ∀ t, Bounds p (stream t)) (mapped : ∀ t, Mapped (stream t))
    (mono : Advancing stream) (service : Service stream) :
    ∃ t, ∀ u, t ≤ u → Complete (stream u) ∧
      ∀ (a : CutMap src (stream u)) (out : Snapshot),
        (∀ d r, Queue.Observed (out d r) ((a.queues d r).stores d r)) →
        ∀ d r, (((a.queues d r).stores d r).map Prod.fst).Nodup ∧
          Queue.Result src d r (out d r) := by
  obtain ⟨t,rest⟩ := eventuallyComplete
    (fun i => fromOwners (bounds i) (mapped i)) mono service
  exact ⟨t,fun u le => ⟨rest u le,fun a => complete a (rest u le)⟩⟩

#assert_proof_axioms complete
#assert_proof_axioms silent
#assert_proof_axioms eventual
end Joint
end N9.Handoff
