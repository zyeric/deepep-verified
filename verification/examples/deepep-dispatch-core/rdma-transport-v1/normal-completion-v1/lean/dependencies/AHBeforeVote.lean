import AHLocated

/-! Recover both B and F2 frame positions for all accesses before the
particular report which supplied this ballot, including a real skip
in lieu of a copy and wait. Indices here are absolute even inside the
nested take prefixes of a payment. -/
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


open N9.ForwarderBatch (Event)
variable {mark write store charge amount : Nat}

def OrderedUses (u : Run a) (c d : D) (s : S) (r : R) (xs : List Global)
    (q write store : Nat) :=
  ∃ i j, ∃ f z : Fin (col s xs).length,
    i < j ∧ j < write ∧ f.val < z.val ∧ z.val < store ∧
    UseAt u c d s r xs q i f (.inspect s q (q%4) ((a.cfg d r).mask s q)) ∧
    if (a.cfg d r).routed s q then
      (∃ k, ∃ m : Fin (col s xs).length, ∃ slot,
        i < k ∧ k < j ∧ f.val < m.val ∧ m.val < z.val ∧
        UseAt u c d s r xs q k m (.copyToNvl s q slot)) ∧
      UseAt u c d s r xs q j z (.fullWait s q) ∧ u.site j = .waitCopy d r
    else UseAt u c d s r xs q j z (.skip s q)

theorem Occurs.orderedUses (occ : Occurs u c d mark s fs v xs o t)
    (limit : write < mark) (seen : During u c d write xs store) (label : LabelAt s xs store b)
    (done : Finished u d s r q write) : OrderedUses u c d s r xs q write store := by
  obtain ⟨i,j,lt,hi,checked,performed⟩ := done
  obtain ⟨f,first⟩ := occ.useAt (by omega : i < mark) checked
  cases routed : (a.cfg d r).routed s q with
  | true =>
    rw [ite_eq_left routed] at performed
    obtain ⟨⟨k,mid,prior,slot,copy⟩,wait,location⟩ := performed
    obtain ⟨m,second⟩ := occ.useAt (by omega : k < mark) copy
    obtain ⟨z,last⟩ := occ.useAt (by omega : j < mark) wait
    have left := first.row.span.strict second.row.span second.row.visible mid
    have right := second.row.span.strict last.row.span last.row.visible prior
    refine ⟨i,j,f,z,lt,hi,Nat.lt_trans left right,last.row.span.strict seen label hi,first,?_⟩
    rw [ite_eq_left routed]
    exact ⟨⟨k,m,slot,mid,prior,left,right,second⟩,last,location⟩
  | false =>
    rw [ite_eq_right (by simp [routed])] at performed
    obtain ⟨z,last⟩ := occ.useAt (by omega : j < mark) performed
    have order := first.row.span.strict last.row.span last.row.visible lt
    refine ⟨i,j,f,z,lt,hi,order,last.row.span.strict seen label hi,first,?_⟩
    rw [ite_eq_right (by simp [routed])]
    exact last

def Traced (u : Run a) (c d : D) (s : S) (r : R) (xs : List Global)
    (charge amount : Nat) (l : Fin (col s xs).length) :=
  let votes := (col s xs).take l.val
  ∃ k j z write poll,
    Vote (spec a c d s) votes r amount k j ∧
    ForwardCredit.Cut (spec a c d s) (votes.take j.val) r k z ∧
    write < poll ∧ poll < charge ∧
    During u c d write xs z.val ∧ During u c d poll xs j.val ∧
    Stored u d s r write k ∧ RangeVote u d s r poll k ∧
    Choice u d s r poll k (votes.get j).action ∧ Since u d poll charge ∧
    ∀ q, q < k → OrderedUses u c d s r xs q write z.val

theorem Occurs.traced (occ : Occurs u c d mark s fs v xs o t)
    (lt : charge < mark) {l : Fin (col s xs).length}
    (record : Ballot u c d s r xs charge amount l) :
    Traced u c d s r xs charge amount l := by
  obtain ⟨k,j,z,h,p,dec,source,lo,early,storeTime,voteTime,real,vote,choice,current⟩ := record
  have part : ((col s xs).take l.val).take j.val <+: col s xs :=
    (List.take_prefix _ _).trans (List.take_prefix _ _)
  have label := earlier (b := .row r (.batchStore ((a.cfg d r).owner.report s) k)) (j := z)
    part (by rw [source.1]; exact List.mem_singleton.mpr rfl)
  exact ⟨k,j,z,h,p,dec,source,lo,early,storeTime,voteTime,real,vote,choice,current,
    fun q hi => occ.orderedUses (by omega : h < mark) storeTime label (real.done q hi)⟩

#assert_proof_axioms Occurs.orderedUses
#assert_proof_axioms Occurs.traced
end Q1.Progress.CreditBridge.Lift
