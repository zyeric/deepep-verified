import AHWaitOwner
import F2Operation

/-! Match an actual hit to A's original F2Operation.Matched and the
downstream Pipeline grant. Only the wait discharges it. Restore both
global coordinates from the same original B visit. -/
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

open ForwardCredit (Named Matched)
variable {ts : Times} {mark : Nat}

def Operation (u : Run a) (c d : D) (s : S) (r : R) (f : List Global)
    (q : Nat) (ts : Times) (i slot : Nat) :=
  let g := spec a c d s
  let frames := col s f
  ∃ z w : Fin frames.length,
    UseAt u c d s r f q i z (.copyToNvl s q slot) ∧
    UseAt u c d s r f q ts.done w (.fullWait s q) ∧
    Matched g frames r q z w ∧
    (∀ z' w', Matched g frames r q z' w' → z = z' ∧ w = w') ∧
    ForwardCredit.ordinal frames r z = (u.owner d r i).nvlTail ∧
    ForwardCredit.ordinal frames r w = (u.owner d r ts.done).nvlTail ∧
    (∀ z', Named g r q .copy (frames.get z').action → z' = z) ∧
    ∀ w', Named g r q .wait (frames.get w').action → w' = w

theorem Visit.operation (x : Visit u d s r q ts) (pair : ts.copy = some (i,slot))
    (occ : Occurs u c d mark s fs v xs o t) (lt : ts.done < mark) :
    Operation u c d s r xs q ts i slot := by
  have active := x.branch
  rw [ite_eq_left (selected (x.matched pair).2.2.1).2.1] at active
  obtain ⟨k,b,pos,_,prior,copy,wait,_⟩ := active
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pair.symm.trans pos))
  obtain ⟨z,first⟩ := occ.useAt (Nat.lt_trans prior lt) copy
  obtain ⟨w,last⟩ := occ.useAt lt wait
  let g := spec a c d s
  have path : ForwardCredit.Run g (v.input s) (col s xs) :=
    (InFlight.Product.project occ.2.1 s).2
  have beginAt : Named g r q .copy ((col s xs).get z).action := ⟨_,first.row.action⟩
  have endAt : Named g r q .wait ((col s xs).get w).action := last.row.action
  obtain ⟨y,h⟩ := ForwardCredit.operation path (b := w) endAt
  have eq := ForwardCredit.unique (valid a c d s) path (j := y) (l := z)
    (r := r) (q := q) (k := .copy) ⟨_,h.issue⟩ beginAt
  subst y
  exact ⟨z,w,first,last,h,fun _ _ alt => h.only (valid a c d s) path alt,
    congrArg N9.ForwarderBatch.State.nvlTail (first.row.aligned.lane r),
    congrArg N9.ForwarderBatch.State.nvlTail (last.row.aligned.lane r),
    fun j act => ForwardCredit.unique (valid a c d s) path (j := j) (l := z) act beginAt,
    fun j act => ForwardCredit.unique (valid a c d s) path (j := j) (l := w) act endAt⟩

theorem Visit.forward (x : Visit u d s r q ts) (pair : ts.copy = some (i,slot))
    (occ : Occurs u c d mark s fs v xs o t) (lt : ts.done < mark) :
    let lane := u.owner d r i
    Operation u c d s r xs q ts i slot ∧ slot = lane.nvlTail % 4 ∧
    ∃ p f act z, Occurs u c d i 0 fs p f act z ∧
      ForwardCredit.Pipeline.localOp r act = .upstream (.reader r (.copyToNvl s q slot)) ∧
      CommVerify.RingProtocol.Grant 4 lane.nvlTail lane.nvlHead
        (ForwardCredit.Pipeline.Receipt (a.policy d) f r lane.nvlHead) := by
  have operationAt := x.operation pair occ lt
  obtain ⟨p,f,l,path,_,_,same⟩ := occ.1
  obtain ⟨_,prior,seen,_⟩ := x.matched pair
  obtain ⟨ring,z,priorFrames,act,b,actual,site,grant⟩ := path.copy (Nat.lt_trans prior lt) seen
  obtain ⟨history,prefixAt,step,extra,eq⟩ := actual
  obtain ⟨endFrames,endEq⟩ := occ.2.2.2
  refine ⟨operationAt,ring,z,priorFrames,act,b,⟨history,prefixAt,step,
    extra ++ l ++ [⟨v,o,t⟩] ++ endFrames,?_⟩,site,grant⟩
  rw [endEq,same,eq]; simp [List.append_assoc]

#assert_proof_axioms Visit.operation
#assert_proof_axioms Visit.forward
end NativeUse
end Q1.Progress.CreditBridge.Lift
