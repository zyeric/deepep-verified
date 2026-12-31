import EBWBase
import O1Cursor

/-! The posted endpoint can refer to any earlier batch, including when
several batches carried the same NVL tail. A positive publication is
backed by a real report at a strictly earlier attempt. -/
namespace Q1.Progress.Output.Evening.Walk
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (State Event Step Inputs)

variable {a : Input} {u : Run a}

theorem ordered (u : Run a) (d r n) :
    ((batches u d r n).map Chain.Batch.tail).Pairwise (· ≤ ·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [append,List.map_append]
    cases hit : batchAt u d r n with
    | none => simpa using ih
    | some b =>
      simp only [Option.toList_some,List.map_singleton]
      refine List.pairwise_append.mpr ⟨ih,by simp,?_⟩
      intro p hp q hq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      obtain rfl := List.mem_singleton.mp hq
      obtain ⟨i,lt,_,_,_,tail⟩ := actual hx
      have now : b.tail = (u.owner d r n).nvlTail := congrArg Chain.Batch.tail (stepAt hit).2
      rw [tail,now]
      exact issuedMono u d r i n (Nat.le_of_lt lt)

theorem upper (u : Run a) (d r n) (b) (hb : b ∈ batches u d r n) :
    b.tail ≤ a.rows d r := by
  obtain ⟨i,_,_,_,_,tail⟩ := actual hb
  rw [tail]
  exact Forward.tail_bound ((u.sound i).endp d r).reached

private def PostedIn (x : State) (xs : List Nat) :=
  (0 < x.nvlPublished → x.nvlPublished ∈ xs) ∧
  (x.phase = .publish → x.nvlTail ∈ xs)

private theorem preserve {cfg : Inputs} {x y : State} {e : Event} {xs : List Nat}
    (edge : Step cfg x e y) (prior : PostedIn x xs) (old : S → Nat) :
    PostedIn y (xs ++ (readBatch old x (some e)).toList.map Chain.Batch.tail) := by
  cases edge with
  | report =>
    exact ⟨fun pos => List.mem_append_left _ (prior.1 pos),
      fun _ => List.mem_append_right _ (List.mem_singleton_self _)⟩
  | publish phase =>
    exact ⟨fun _ => List.mem_append_left _ (prior.2 phase),by intro h; contradiction⟩
  | @poll sample _ _ =>
    refine ⟨fun pos => List.mem_append_left _ (prior.1 pos),?_⟩
    by_cases ready : x.pollReady sample <;> simp [State.polled,ready]
  | readNvlHead phase _ _ =>
    refine ⟨fun pos => List.mem_append_left _ (prior.1 pos),?_⟩
    simp [phase]
  | outer | room | inspect | skip | copy | waited | retire =>
    exact ⟨fun pos => List.mem_append_left _ (prior.1 pos),by intro h; contradiction⟩

private theorem prefixPosted (cold : u.state 0 = World.initial a) (d r i) :
    PostedIn (u.owner d r i) ((batches u d r i).map Chain.Batch.tail) := by
  induction i with
  | zero =>
    rw [Run.owner,cold]
    exact ⟨fun pos => (Nat.lt_irrefl 0 pos).elim,by intro h; contradiction⟩
  | succ i ih =>
    rw [append,List.map_append,batchAt]
    cases hit : u.event d r i with
    | none => rw [u.ignored hit]; simpa [readBatch] using ih
    | some e => exact preserve (u.emitted hit) ih _

theorem published (cold : u.state 0 = World.initial a) (d r) {i n : Nat}
    (le : i ≤ n) (pos : 0 < posted u d r i) :
    posted u d r i ∈ (batches u d r n).map Chain.Batch.tail := by
  obtain ⟨b,hb,tail⟩ := List.mem_map.mp ((prefixPosted cold d r i).1 pos)
  obtain ⟨k,lt,hit⟩ := List.mem_filterMap.mp hb
  exact List.mem_map.mpr ⟨b,List.mem_filterMap.mpr ⟨k,
    List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp lt) le),hit⟩,tail⟩

#assert_proof_axioms ordered
#assert_proof_axioms upper
#assert_proof_axioms published
#print axioms ordered
#print axioms upper
#print axioms published
end Q1.Progress.Output.Evening.Walk
