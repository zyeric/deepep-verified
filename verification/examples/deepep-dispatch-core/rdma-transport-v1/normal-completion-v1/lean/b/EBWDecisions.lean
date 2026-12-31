import EBWBase
import O1Selection

/-! Pending votes belong to the open batch. Inspection alone contributes
no decision. A copy has already voted when its full wait is pending. -/
namespace Q1.Progress.Output.Evening.Walk
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (State Event Step Inputs BatchBounds Reached reached_invariant)

variable {a : Input} {u : Run a} {n : Nat}

def interval (s : S) (lo hi : Nat) : List Chain.Pos :=
  (List.range' lo (hi-lo)).map fun i => (s,i)

theorem more (s : S) {lo i : Nat} (h : lo ≤ i) :
    interval s lo (i+1) = interval s lo i ++ [(s,i)] := by
  simp only [interval,show i+1-lo=i-lo+1 by omega,List.range'_1_concat,
    Nat.add_sub_of_le h,List.map_append,List.map_singleton]

def pending (x : State) : List Chain.Pos :=
  match x.phase with
  | .loop b | .route b => interval b.source (x.rdmaHead b.source) b.ordinal
  | .waitCopy b => interval b.source (x.rdmaHead b.source) (b.ordinal+1)
  | _ => []

private theorem stepVotes {cfg : Inputs} {x y : State} {e : Event}
    (reach : Reached cfg x) (edge : Step cfg x e y) (old : S → Nat) :
    pending x ++ (Bridge.vote (some e)).toList =
      Chain.examined (readBatch old x (some e)).toList ++ pending y := by
  have inv := (reached_invariant reach).bounds
  cases edge with
  | @poll sample phase _ =>
    by_cases ready : x.pollReady sample <;>
      simp [pending,phase,State.polled,ready,interval,Bridge.vote,readBatch,Chain.examined]
  | @skip b phase _ | @copy b phase _ =>
    have ok : BatchBounds x b 1 := by simpa [State.batchBounds,phase] using inv
    rw [show pending x = interval b.source (x.rdmaHead b.source) b.ordinal by simp [pending,phase]]
    exact (more b.source ok.fromHead).symm
  | @report b phase stop =>
    have ok : BatchBounds x b 0 := by simpa [State.batchBounds,phase] using inv
    have exit : b.ordinal = b.limit := by have := ok.cursor; omega
    rw [show pending x = interval b.source (x.rdmaHead b.source) b.ordinal by simp [pending,phase]]
    rw [exit]
    change interval b.source (x.rdmaHead b.source) b.limit ++ [] =
      (interval b.source (x.rdmaHead b.source) b.limit ++ []) ++ []
    simp
  | inspect phase _ =>
    simp [pending,phase,State.inspected,Bridge.vote,readBatch,Chain.examined]
  | waited phase =>
    simp [pending,phase,N9.ForwarderBatch.Batch.next,Bridge.vote,readBatch,Chain.examined]
  | outer phase _ | readNvlHead phase _ _ | room phase _ | publish phase | retire phase _ =>
    simp [pending,phase,Bridge.vote,readBatch,Chain.examined]

theorem oneVote (u : Run a) (d r i) :
    pending (u.owner d r i) ++ (Bridge.vote (u.event d r i)).toList =
      Chain.examined (batchAt u d r i).toList ++ pending (u.owner d r (i+1)) := by
  unfold batchAt
  cases hit : u.event d r i with
  | none => rw [u.ignored hit]; simp [Bridge.vote,readBatch,Chain.examined]
  | some e => exact stepVotes ((u.sound i).endp d r).reached (u.emitted hit) _

theorem decisionPrefix (cold : u.state 0 = World.initial a) (d r n) :
    Chain.examined (batches u d r n) ++ pending (u.owner d r n) = Bridge.votes u d r n := by
  induction n with
  | zero => rw [Run.owner,cold]; rfl
  | succ n ih =>
    have app (xs ys : Chain.Log) :
        Chain.examined (xs ++ ys) = Chain.examined xs ++ Chain.examined ys :=
      List.flatMap_append
    rw [append,app,List.append_assoc,← oneVote,← List.append_assoc,ih,Bridge.votes,Bridge.votes,
      addOne _ n]

theorem examined (cold : u.state 0 = World.initial a)
    (done : Complete a (u.cut n)) (d r) :
    Chain.examined (batches u d r n) = Bridge.votes u d r n := by
  have ended : (u.owner d r n).phase = .retired :=
    (reached_invariant ((u.sound n).endp d r).reached).retired.mp (done.retired d r)
  simpa [pending,ended] using decisionPrefix cold d r n

#assert_proof_axioms decisionPrefix
#assert_proof_axioms examined
#print axioms decisionPrefix
#print axioms examined
end Q1.Progress.Output.Evening.Walk
