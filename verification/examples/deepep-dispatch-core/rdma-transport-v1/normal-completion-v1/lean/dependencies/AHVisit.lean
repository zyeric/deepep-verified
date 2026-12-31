import AHUseOnce

/-! The inspection, optional copy (including its NVL slot), and
release of each absolute row ticket have one set of actual positions.
These positions are shared by all longer traces with the same offers. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace NativeUse
open N9.ForwarderBatch (Batch Event)
open ForwardCredit (view View Change Use)
open Extra.Fifo (Cross once)
variable {v' : Run a} {e : Event} {knd : Use} {slot mask : Nat}

structure Times where
  inspect : Nat
  copy : Option (Nat × Nat)
  done : Nat
  deriving DecidableEq

structure Visit (u : Run a) (d : D) (s : S) (r : R) (q : Nat) (ts : Times) : Prop where
  seen : Inspect u d s r q ts.inspect
  before : ts.inspect < ts.done
  branch : if (a.cfg d r).routed s q then
    ∃ k slot, ts.copy = some (k,slot) ∧ ts.inspect < k ∧ k < ts.done ∧
      Access u d s r q k (.copyToNvl s q slot) ∧ Access u d s r q ts.done (.fullWait s q) ∧
      u.site ts.done = .waitCopy d r
    else ts.copy = none ∧ Access u d s r q ts.done (.skip s q)

variable {ts ts' : Times}

theorem visit (done : Finished u d s r q n) :
    ∃ ts : Times, ts.done < n ∧ Visit u d s r q ts := by
  obtain ⟨i,j,lt,hi,seen,rest⟩ := done
  cases on : (a.cfg d r).routed s q with
  | true =>
    rw [ite_eq_left on] at rest
    obtain ⟨⟨k,prior,after,slot,x⟩,wait,site⟩ := rest
    refine ⟨⟨i,some (k,slot),j⟩,hi,seen,lt,?_⟩
    rw [ite_eq_left on]
    exact ⟨k,slot,rfl,prior,after,x,wait,site⟩
  | false =>
    rw [ite_eq_right (by simp [on])] at rest
    refine ⟨⟨i,none,j⟩,hi,seen,lt,?_⟩
    rw [ite_eq_right (by simp [on])]
    exact ⟨rfl,rest⟩

theorem Visit.freed (x : Visit u d s r q ts) : Cross (atUse u d s r .wait) ts.done q := by
  have p := x.branch
  split at p
  · obtain ⟨_,_,_,_,_,_,done,_⟩ := p
    exact waited done.1
  exact (skipped p.2.1).1

theorem Visit.unique (x : Visit u d s r q ts) (y : Visit u d s r q ts') : ts = ts' := by
  have first := once (frontier u d s r _) (inspection x.seen.1).1 (inspection y.seen.1).1
  have last := once (frontier u d s r _) x.freed y.freed
  have cpy : ts.copy = ts'.copy := by
    have left := x.branch
    have right := y.branch
    cases on : (a.cfg d r).routed s q with
    | true =>
      rw [ite_eq_left on] at left right
      obtain ⟨a',m,l,_,_,act,_⟩ := left
      obtain ⟨b',z,r',_,_,post,_⟩ := right
      have same := once (frontier u d s r _) (selected act.1).1 (selected post.1).1
      subst b'
      have slot := (Event.copyToNvl.inj (Option.some.inj (act.1.symm.trans post.1))).2.2
      rw [l,r',slot]
    | false =>
      rw [ite_eq_right (by simp [on])] at left right
      exact left.1.trans right.1.symm
  cases ts; cases ts'
  simp only [Times.mk.injEq]
  exact ⟨first,cpy,last⟩

theorem Visit.transfer (x : Visit u d s r q ts) (same : Same u v' n) (lt : ts.done < n) :
    Visit v' d s r q ts := by
  refine ⟨same.access (Nat.lt_trans x.before lt) x.seen,x.before,?_⟩
  have p := x.branch
  cases on : (a.cfg d r).routed s q with
  | true =>
    rw [ite_eq_left on] at p
    rw [ite_eq_left rfl]
    obtain ⟨k,slot,code,low,hi,copy,wait,atWait⟩ := p
    exact ⟨k,slot,code,low,hi,same.access (Nat.lt_trans hi lt) copy,
      same.access lt wait,(same.site lt).symm.trans atWait⟩
  | false =>
    rw [ite_eq_right (by simp [on])] at p
    rw [ite_eq_right Bool.false_ne_true]
    exact ⟨p.1,same.access lt p.2⟩

theorem Visit.onlyInspect (x : Visit u d s r q ts)
    (action : u.event d r i = some (.inspect s q slot mask)) :
    i = ts.inspect ∧ slot = q%4 ∧ mask = (a.cfg d r).mask s q :=
  ⟨once (frontier u d s r _) (inspection action).1 (inspection x.seen.1).1,(inspection action).2⟩

theorem Visit.onlyCopy (x : Visit u d s r q ts)
    (action : u.event d r i = some (.copyToNvl s q slot)) : ts.copy = some (i,slot) := by
  have hit := (selected action).2.1
  have choice := x.branch
  rw [ite_eq_left hit] at choice
  obtain ⟨k,b,eq,_,_,act,_⟩ := choice
  have same := once (frontier u d s r _) (selected action).1 (selected act.1).1
  subst k
  have tag := (Event.copyToNvl.inj (Option.some.inj (act.1.symm.trans action))).2.2
  rw [eq,tag]

#assert_proof_axioms visit
#assert_proof_axioms Visit.unique
#assert_proof_axioms Visit.transfer
#assert_proof_axioms Visit.onlyInspect
#assert_proof_axioms Visit.onlyCopy
end NativeUse
end Q1.Progress.CreditBridge.Lift
