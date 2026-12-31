import EBWClip

/-! A batch is accounted at its store, one instruction before publishing
the NVL tail. A zero-hit batch still contributes one journal entry. -/
namespace Q1.Progress.Output.Evening.Walk
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (State Event Step Inputs Reached)

def committed (x : State) :=
  match x.phase with
  | .publish => x.nvlTail
  | _ => x.nvlPublished

variable {cfg : Inputs} {p : Chain.Streams} {r : R} {x y : State} {e : Event}
variable {a : Input} {u : Run a} {d : D}

private theorem advance (data : Faithful cfg p r) (reach : Reached cfg x)
    (edge : Step cfg x e y) (old : S → Nat) (rest : Chain.Log) :
    Chain.spans p r cfg.nvlChunk (committed x)
      ((readBatch old x (some e)).toList ++ rest) =
    Chain.spans p r cfg.nvlChunk (committed y) rest := by
  cases edge with
  | @report b phase stop =>
    have legal := rowLegal data reach phase stop old
    rw [show committed x = x.nvlPublished by simp [committed,phase]]
    change Chain.spans p r cfg.nvlChunk x.nvlPublished (row old x b.source b.limit :: rest) =
      Chain.spans p r cfg.nvlChunk x.nvlTail rest
    rw [Chain.spans,decide_eq_true legal]
    rfl
  | @poll sample phase _ =>
    by_cases ready : x.pollReady sample <;> simp [committed,phase,State.polled,ready,readBatch]
  | inspect phase _ =>
    simp [committed,phase,State.inspected,readBatch]
  | copy phase _ =>
    simp [committed,phase,State.selected,readBatch]
  | outer phase _ | readNvlHead phase _ _ | room phase _ | skip phase _
  | waited phase | publish phase | retire phase _ =>
    simp [committed,phase,readBatch]

theorem spanPrefix (data : Faithful (a.cfg d r) p r) (cold : u.state 0 = World.initial a)
    (n : Nat) (rest : Chain.Log) :
    Chain.spans p r (a.cfg d r).nvlChunk 0 (batches u d r n ++ rest) =
      Chain.spans p r (a.cfg d r).nvlChunk (committed (u.owner d r n)) rest := by
  induction n generalizing rest with
  | zero => rw [Run.owner,cold]; rfl
  | succ n ih =>
    rw [append,List.append_assoc,ih,batchAt]
    cases hit : u.event d r n with
    | none => rw [u.ignored hit]; rfl
    | some e =>
      exact advance data ((u.sound n).endp d r).reached (u.emitted hit) _ rest

theorem legal (data : Faithful (a.cfg d r) p r) (cold : u.state 0 = World.initial a)
    (n : Nat) : Chain.spans p r 2 0 (batches u d r n) = true := by
  have h := spanPrefix data cold n []
  rw [List.append_nil] at h
  exact h

#assert_proof_axioms spanPrefix
#assert_proof_axioms legal
#print axioms spanPrefix
end Q1.Progress.Output.Evening.Walk
