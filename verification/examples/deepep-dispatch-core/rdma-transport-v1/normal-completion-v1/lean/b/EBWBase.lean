import ChainWalk
import ControlOrder

/-! A batch enters the journal at the actual report instruction. The
secondary cache remembers the sampled offer at the previous report of
that source. It never invents an owner instruction or a new clock. -/
namespace Q1.Progress.Output.Evening.Walk
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (Event State Step Inputs Reached setSource Owner)
open Extra.Fifo (report)

variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {i n : Nat} {b : Chain.Batch}

def remember (old : S → Nat) (x : State) : Option Event → S → Nat
  | some (.batchStore addr _) => setSource old addr.column (x.rdmaTail addr.column)
  | _ => old

def prevUpper (u : Run a) (d : D) (r : R) : Nat → S → Nat
  | 0 => fun _ => 0
  | i+1 => remember (prevUpper u d r i) (u.owner d r i) (u.event d r i)

def row (old : S → Nat) (x : State) (s : S) (hi : Nat) : Chain.Batch :=
  ⟨s,x.rdmaHead s,hi,x.rdmaTail s,decide (x.rdmaHead s < old s),x.nvlTail⟩

def readBatch (old : S → Nat) (x : State) : Option Event → Option Chain.Batch
  | some (.batchStore addr hi) => some (row old x addr.column hi)
  | _ => none

def batchAt (u : Run a) (d : D) (r : R) (i : Nat) :=
  readBatch (prevUpper u d r i) (u.owner d r i) (u.event d r i)

def batches (u : Run a) (d : D) (r : R) (n : Nat) : Chain.Log :=
  (List.range n).filterMap (batchAt u d r)

theorem addOne {α : Type} (f : Nat → Option α) (n : Nat) :
    (List.range (n+1)).filterMap f = (List.range n).filterMap f ++ (f n).toList := by
  rw [List.range_succ,List.filterMap_append]
  simp only [List.filterMap_cons,List.filterMap_nil]
  cases f n <;> rfl

theorem append (u : Run a) (d r n) :
    batches u d r (n+1) = batches u d r n ++ (batchAt u d r n).toList :=
  addOne (batchAt u d r) n

private theorem origin {cfg : Inputs} {x y : State} {e : Event} {old : S → Nat}
    (edge : Step cfg x e y) (found : readBatch old x (some e) = some b) :
    e = .batchStore (cfg.owner.report b.s) b.hi ∧ b = row old x b.s b.hi := by
  cases edge <;> try contradiction
  case report =>
    obtain rfl := Option.some.inj found
    exact ⟨rfl,rfl⟩

theorem stepAt (found : batchAt u d r i = some b) :
    u.Stores d r b.s i b.hi ∧
    b = row (prevUpper u d r i) (u.owner d r i) b.s b.hi := by
  unfold batchAt at found
  cases event : u.event d r i with
  | none => rw [event] at found; contradiction
  | some e =>
    rw [event] at found
    obtain ⟨eq,shape⟩ := origin (u.emitted event) found
    exact ⟨event.trans (congrArg some eq),shape⟩

theorem actual (hb : b ∈ batches u d r n) :
    ∃ i, i < n ∧ u.Stores d r b.s i b.hi ∧
      b.lo = (u.owner d r i).rdmaHead b.s ∧ b.upper = (u.owner d r i).rdmaTail b.s ∧
      b.tail = (u.owner d r i).nvlTail := by
  obtain ⟨i,lt,hit⟩ := List.mem_filterMap.mp hb
  obtain ⟨store,shape⟩ := stepAt hit
  exact ⟨i,List.mem_range.mp lt,store,congrArg Chain.Batch.lo shape,
    congrArg Chain.Batch.upper shape,congrArg Chain.Batch.tail shape⟩

private theorem emittedReport {cfg : Inputs} {x y : State} {e : Event}
    (reach : Reached cfg x) (edge : Step cfg x e y) (old : S → Nat) (s : S) :
    ((readBatch old x (some e)).toList.filter (fun b => b.s == s)).map Chain.Batch.hi =
      (if x.rdmaHead s < y.rdmaHead s then some (y.rdmaHead s) else none).toList := by
  cases edge with
  | @report b phase stop =>
    have lt := (N9.ForwarderBatch.actual_batch_store reach (Step.report phase stop)
      b.source b.limit (by simp [Event.reportAt])).1
    by_cases same : s = b.source
    · subst s
      simp [readBatch,row,Owner.report,State.reported,lt]
    · simp [readBatch,row,Owner.report,State.reported,same,Ne.symm same]
  | outer | readNvlHead | room | poll | inspect | skip | copy | waited | publish | retire =>
    exact (show [] = (if x.rdmaHead s < x.rdmaHead s then some (x.rdmaHead s)
      else none).toList by simp)

theorem reportAt (u : Run a) (d r s i) :
    ((batchAt u d r i).toList.filter (fun b => b.s == s)).map Chain.Batch.hi =
      (if report u d s r i < report u d s r (i+1) then some (report u d s r (i+1))
        else none).toList := by
  unfold batchAt
  change _ = (if (u.owner d r i).rdmaHead s < (u.owner d r (i+1)).rdmaHead s
    then some ((u.owner d r (i+1)).rdmaHead s) else none).toList
  cases event : u.event d r i with
  | none => rw [u.ignored event]; simp [readBatch]
  | some e =>
    exact emittedReport ((u.sound i).endp d r).reached (u.emitted event) _ s

theorem reports (u : Run a) (d r s n) :
    ((batches u d r n).filter (fun b => b.s == s)).map Chain.Batch.hi =
      (List.range n).filterMap fun i =>
        if report u d s r i < report u d s r (i+1) then some (report u d s r (i+1))
        else none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [append,List.filter_append,List.map_append,ih,addOne _ n,reportAt]

#assert_proof_axioms actual
#assert_proof_axioms reports
#print axioms actual
#print axioms reports
end Q1.Progress.Output.Evening.Walk
