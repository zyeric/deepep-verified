import BCertifiedFork

namespace Q1.Progress.Native.Joint.Stream
variable {E : Type} {a : Input} {u : Run a} {emit : Select E} {stop : World → Bool}

def Sorted (log : List (Nat × E)) := log.Pairwise (fun x y => y.1 < x.1)

theorem prepend {p : Output E} (h : Exact u stop emit p) (ord : Sorted p.log) (o : Option E) :
    Sorted (add p.last.attempts o p.log) := by
  cases o with
  | none => exact ord
  | some x =>
    refine List.pairwise_cons.mpr ⟨?_,ord⟩
    rintro ⟨i,b⟩ mem
    exact ((h.records i b).mp mem).1

theorem descending {p : Output E} (h : Exact u stop emit p) (ord : Sorted p.log) (fuel : Nat) :
    Sorted (scan a stop emit u.offer p fuel).log := by
  induction fuel generalizing p with
  | zero => exact ord
  | succ fuel ih =>
    simp only [scan]
    split
    · exact ord
    · rename_i more
      exact ih (next h more) (prepend h ord _)

theorem sorted (u : Run a) (stop : World → Bool) (emit : Select E) (fuel : Nat) :
    Sorted (run a stop emit u.offer (u.state 0) fuel).log := by
  have start : Exact u stop emit ⟨⟨0,u.state 0⟩,[]⟩ :=
    ⟨rfl,fun i lt => (Nat.not_lt_zero i lt).elim,fun i x => by simp⟩
  exact descending start List.Pairwise.nil fuel

theorem Sorted.once {log : List (Nat × E)} (h : Sorted log) : (log.map Prod.fst).Nodup :=
  List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (h.imp (fun lt => Nat.ne_of_gt lt)))

#assert_proof_axioms prepend
#assert_proof_axioms descending
#assert_proof_axioms sorted
#assert_proof_axioms Sorted.once
end Q1.Progress.Native.Joint.Stream

namespace Q1.Progress.Native.Joint.Observe
open Routed (recorded)
variable {c : D} {fuel : Nat} {v : Pair.Trace recorded}

theorem strict (c : D) (fuel : Nat) : Stream.Sorted (inspect c fuel).reverseLog ∧
    ((inspect c fuel).reverseLog.map Prod.fst).Nodup := by
  suffices h : Stream.Sorted (inspect c fuel).reverseLog from ⟨h,h.once⟩
  change Stream.Sorted (collect c fuel).log
  unfold collect
  dsimp only
  rw [offers]
  exact Stream.sorted (trace c) _ _ _

theorem noStale (h : Realizes v (tape whole.offer (inspect c fuel).cut)) :
    Backed (v.channel c) (inspect c fuel).cut := by
  have init : Realizes whole (tape whole.offer (inspect c fuel).cut) := ⟨rfl,by rw [tape_length]⟩
  have eq := h.coincide init c
  rw [tape_length] at eq
  apply backedFresh
  intro i le l
  rw [eq.offers i le,← offers]
  unfold order
  split <;> rfl

theorem exactAmount {x : Stamp} {p : Positions}
    (h : Realizes v (tape whole.offer (inspect c fuel).cut))
    (old : Journey (inspect c fuel) v c x p) :
    (line (v.channel c) x.read).requested = some (x.request,x.amount) := by
  have times := old.source.aligned
  have exactVal := old.source.paid.bill.exact (noStale h) (by omega)
  have tok := ticketUnique old.source.original.hit (denseFour c).1
    (old.source.original.ticket.trans (denseFour c).2.symm)
  rw [tok] at exactVal
  rw [old.reception.sample,exactVal]
  rfl

#assert_proof_axioms strict
#assert_proof_axioms noStale
#assert_proof_axioms exactAmount
end Q1.Progress.Native.Joint.Observe
