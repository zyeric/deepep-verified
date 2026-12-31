import EACredit
import EAQueue

/-! The minimal common fields needed by a same-clock output consumer.
This module does not import output bytes or assume a control or data RF. -/
namespace Q1.Progress.Evening
open CreditBridge CreditBridge.Lift Viability
variable {l : Launch} {v w : Pair.Trace l} {n i : Nat}

structure ForDomain (v : Pair.Trace l) (n : Nat) (d : D) : Prop where
  reads : ∀ c, Reads (v.channel c) d n
  credit : ∀ c, Native.Backed (v.channel c) n
  queues : ∀ c, Queues (v.channel c) d n

theorem Provider.domain (p : Provider v n) (d : D) : ForDomain v n d :=
  ⟨fun c => p.histories c d,Evening.credit p.accepted,fun c => p.words.queues c d⟩

structure Delivery (v : Pair.Trace l) (n : Nat) : Prop where
  provider : Provider v n
  done : v.Finished n
  history : Native.Joint.CompleteHistory v n
  inputs : ∀ d, ForDomain v n d
  endpoint : ∀ c d i, ReadAt (v.channel c) d i
  lines : Nonempty (∀ c d, Stream (v.channel c) c d)

theorem Result.deliver (r : Result v w n) (h : ∀ i, Backed w i) :
    Eventually (fun i => n < i ∧ Delivery w i) := by
  have cold := r.contract.cold
  obtain ⟨k,finish⟩ := r.finish
  refine ⟨max (n+1) k,?_⟩
  intro i hi
  have hst := finish i (by omega)
  have p := provide cold ((full_iff cold i).mpr ⟨before r.allowed i,h i⟩)
  exact ⟨by omega,p,hst.done,hst,p.domain,fun c d t => (r.allowed t c d).1,
    ⟨fun c d => Classical.choice (streams cold r.allowed c d)⟩⟩

/-- Specified trace. Its future is not silently switched to a new schedule. -/
theorem deliver (cold : v.state 0 = Pair.initial l) (fair : v.Fair)
    (accepted : ∀ i, FullStep v i) (n : Nat) :
    Eventually (fun i => n < i ∧ Delivery v i) := by
  have full (i) : Full v i := fun t _ => accepted t
  have ok : Controlled v := fun i => (provide cold (full (i+1))).accepted i (Nat.lt_succ_self _)
  exact (specified cold ok fair n).deliver (fun i => (provide cold (full i)).words)

theorem actualDelivery (l : Launch) (n : Nat) :
    Eventually (fun i => n < i ∧ Delivery (Native.Joint.Execute.actual l) i) :=
  (finalAt l n).1.deliver (actualBacked l)

theorem nextDelivery (cold : v.state 0 = Pair.initial l) (h : Full v n) :
    ∃ w, Result v w n ∧ Eventually (fun i => n < i ∧ Delivery w i) := by
  obtain ⟨pre,all⟩ := (full_iff cold _).mp h
  obtain ⟨w,r,tail⟩ := Evening.extend cold pre
  exact ⟨w,r,r.deliver (carry r.kept.same all tail)⟩

#assert_proof_axioms Provider.domain
#assert_proof_axioms Result.deliver
#assert_proof_axioms deliver
#assert_proof_axioms actualDelivery
#assert_proof_axioms nextDelivery
end Q1.Progress.Evening
