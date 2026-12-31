import EBWBase
import O1Channel

/-! A nonempty RDMA offer is stable up to its owner store. This is
why a mark extracted at inspection can be compared to a batch sampled
at the report, even in the presence of other owners and sources. -/
namespace Q1.Progress.Output.Evening.Mark
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (State Step Event Inputs)
open Extra.Fifo (Cross report)
open Output.Port (Sheet channel Index count visitAt)

variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {i j k q n : Nat}
  {B : Launch} {v : Pair.Trace B} {c : D}

private theorem keep {cfg : Inputs} {x y : State} {e : Event}
    (edge : Step cfg x e y) (room : x.rdmaHead s < x.rdmaTail s) :
    y.rdmaTail s = x.rdmaTail s := by
  cases edge with
  | @poll sample _ admitted =>
    by_cases eq : s = x.candidate
    · subst s
      cases sample with
      | none => simp [State.polled,State.polledTail]
      | some _ => exact (Nat.ne_of_lt room admitted.1.2).elim
    · simp [State.polled,eq]
  | outer | readNvlHead | room | inspect | skip | copy | waited | report | publish | retire => rfl

theorem stable (le : i ≤ j) (unpaid : (u.owner d r j).rdmaHead s < (u.owner d r i).rdmaTail s) :
    (u.owner d r j).rdmaTail s = (u.owner d r i).rdmaTail s := by
  induction le with
  | refl => rfl
  | @step j _ ih =>
    have step : (u.owner d r j).rdmaHead s ≤ (u.owner d r (j+1)).rdmaHead s :=
      ((u.mono j).port d r).report s
    have lt := Nat.lt_of_le_of_lt step unpaid
    have eq := ih lt
    rw [← eq] at lt ⊢
    cases e : u.event d r j with
    | none => rw [u.ignored e]
    | some _ => exact keep (u.emitted e) lt

variable (w : Sheet v c d n) (walk : R → Chain.Walk)

theorem ticket (store : (v.channel c).Stores d r s j k)
    (lo : ((v.channel c).owner d r j).rdmaHead s ≤ q) (hi : q < k) :
    ((channel w walk).rx r s q).upper = ((v.channel c).owner d r j).rdmaTail s ∧
    ((channel w walk).rx r s q).report = j := by
  obtain ⟨_,upper,atJ,_⟩ := (v.channel c).storeProperties _ _ store
  have crossed : Cross (report (v.channel c) d s r) j q :=
    ⟨lo,Nat.lt_of_lt_of_eq hi atJ.symm⟩
  let i : Index B c d s := ⟨q,Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le hi upper) (count B c d s).symm⟩
  let x := w s i
  have eq : j = (x.reader r).report := (x.reader r).actual.path.uniqueStore j crossed
  have times := x.times r
  have reach : (x.reader r).inspect ≤ j := by omega
  have paid := Nat.lt_of_le_of_lt lo (x.upper r).1
  rw [visitAt w walk i]
  exact ⟨(stable reach paid).symm,eq.symm⟩

theorem batch (r) (b) (h : b ∈ Walk.batches (v.channel c) d r n) :
    (channel w walk).batchMark r b := by
  obtain ⟨i,_,store,before,upper,_⟩ := Walk.actual h
  intro q mem
  simp [List.mem_range'] at mem
  obtain ⟨k,lt,eq⟩ := mem
  have l : b.lo ≤ q := by omega
  have hi : q < b.hi := by omega
  obtain ⟨limit,atQ⟩ := ticket w walk store (Nat.le_trans (Nat.le_of_eq before.symm) l) hi
  have atLo := (ticket w walk store (Nat.le_of_eq before.symm) (Nat.lt_of_le_of_lt l hi)).2
  exact ⟨limit.trans upper.symm,atQ.trans atLo.symm⟩

#assert_proof_axioms stable
#assert_proof_axioms ticket
#assert_proof_axioms batch
#print axioms batch
end Q1.Progress.Output.Evening.Mark
