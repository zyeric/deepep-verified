import EBCreditBase
import EBWSpan
import EBResolve

/-! Derive all local cache equations by examining only native transitions.
A read while blocked may go backwards. The value at the next successful
reservation is necessarily larger than the previous cache in that case. -/
namespace Q1.Progress.Output.Evening.Reserve
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (State Event Step Inputs Reached reached_nvl_bounds)
open Walk (committed readBatch prevUpper)

variable {a : Input} {u : Run a} {d : D} {r : R} {n : Nat}

def record (x : State) (b : Chain.Batch) : Snapshot := ⟨x.nvlPublished,b.tail,x.nvlHead⟩

def rows (u : Run a) (d : D) (r : R) (n : Nat) :=
  (List.range n).filterMap fun i => (Walk.batchAt u d r i).map (record (u.owner d r i))

theorem tails (u : Run a) (d r n) :
    (Walk.batches u d r n).map Chain.Batch.tail = (rows u d r n).map Snapshot.hi := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Walk.append,List.map_append,ih,rows,rows,Walk.addOne _ n,List.map_append]
    cases h : Walk.batchAt u d r n <;> rfl

def Holds (x : State) (xs : List Snapshot) :=
  Legal xs ∧ committed x = recent xs Snapshot.hi ∧
    (committed x+2 ≤ recent xs Snapshot.head+4 → x.nvlHead = recent xs Snapshot.head)

private theorem maintain {x y : State} {e : Event} {xs : List Snapshot}
    (reach : Reached (a.cfg d r) x) (edge : Step (a.cfg d r) x e y)
    (h : Holds x xs) (old : S → Nat) :
    Holds y (xs ++ ((readBatch old x (some e)).map (record x)).toList) := by
  have bounds := reached_nvl_bounds reach (by change 0 < 2; decide)
  obtain ⟨good,tail,stable⟩ := h
  cases edge with
  | @report b phase _ =>
    have here : committed x = x.nvlPublished := by simp [committed,phase]
    rw [here] at tail stable
    have bound := bounds.2
    simp only [phase] at bound
    obtain ⟨⟨fill,room⟩,lim,_⟩ := bound
    change x.nvlPublished+2 ≤ 4+x.nvlHead at room
    change b.sent ≤ 2 at lim
    have le := bounds.1
    let z : Snapshot := ⟨x.nvlPublished,x.nvlTail,x.nvlHead⟩
    have legal : Allowed (recent xs Snapshot.hi) (recent xs Snapshot.head) z := by
      unfold Allowed
      dsimp only [z]
      rw [← tail]
      exact ⟨rfl,by omega,le,by omega,by omega,by omega,stable⟩
    change Holds (x.reported b) (xs ++ [z])
    refine ⟨snoc good legal,?_,?_⟩
    · rw [recent_last]; rfl
    · rw [recent_last]; exact fun _ => rfl
  | readNvlHead phase full _ =>
    have ready : x.nvlTail = x.nvlPublished := by simpa [phase] using bounds.2
    rw [show committed x = x.nvlPublished by simp [committed,phase]] at tail stable
    simp only [Holds,readBatch,Option.map_none,Option.toList_none,List.append_nil,committed,phase]
    refine ⟨good,tail,?_⟩
    intro room
    have eq := stable room
    apply False.elim
    apply full
    change x.nvlTail + 2 ≤ 4 + x.nvlHead
    omega
  | @poll sample phase _ =>
    by_cases ready : x.pollReady sample <;>
      simp [Holds,committed,phase,State.polled,ready,readBatch] at tail stable ⊢ <;>
      exact ⟨good,tail,stable⟩
  | inspect phase _ | copy phase _ | outer phase _ | room phase _ | skip phase _
  | waited phase | publish phase | retire phase _ =>
    simp [Holds,committed,phase,State.inspected,State.selected,readBatch] at tail stable ⊢
    exact ⟨good,tail,stable⟩

theorem history (cold : u.state 0 = World.initial a) (d r n) :
    Holds (u.owner d r n) (rows u d r n) := by
  induction n with
  | zero =>
    rw [Run.owner,cold]
    exact ⟨by simp [Legal,rows],rfl,fun _ => rfl⟩
  | succ n ih =>
    rw [rows,Walk.addOne _ n,Walk.batchAt]
    cases hit : u.event d r n with
    | none => rw [u.ignored hit];simpa [rows,readBatch] using ih
    | some e => exact maintain ((u.sound n).endp d r).reached (u.emitted hit) ih _

theorem permits {q : Q} (cold : u.state 0 = World.initial a) (reads : Receive.Sources u d n)
    (size : q.n = taken u d r n) (batch : q.stop = Receive.stop u d r n)
    (cap : q.capacity = 4) (endpoints : q.tails = (Walk.batches u d r n).map Chain.Batch.tail) :
    (credit (rows u d r n)).fits q := by
  apply fits (history cold d r n).1 cap (endpoints.trans (tails u d r n))
  intro x mem
  obtain ⟨i,inside,found⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact Receive.paid cold reads size batch (Nat.le_of_lt (List.mem_range.mp inside))

#assert_proof_axioms history
#assert_proof_axioms permits
#print axioms permits
end Q1.Progress.Output.Evening.Reserve
