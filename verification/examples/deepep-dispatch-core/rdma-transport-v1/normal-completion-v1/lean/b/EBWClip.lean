import EBWDecisions

/-! The reported NVL delta counts hits in the half-open input interval.
Only the selection that fills a chunk can shorten an active scan, and
its ticket must be the last ticket of that shortened scan. -/
namespace Q1.Progress.Output.Evening.Walk
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (State Event Step Inputs Batch BatchBounds Reached
  reached_invariant reached_nvl_bounds)

structure Faithful (cfg : Inputs) (p : Chain.Streams) (r : R) : Prop where
  positive : 0 < cfg.nvlChunk
  size : ∀ s, cfg.total s = (p s).length
  bit : ∀ s i, Chain.takes p r (s,i) = cfg.routed s i

def Sized (cfg : Inputs) (p : Chain.Streams) (r : R) (x : State)
    (b : Batch) (cursor : Nat) :=
  ((interval b.source (x.rdmaHead b.source) cursor).filter (Chain.takes p r)).length = b.sent ∧
  (b.limit < x.rdmaTail b.source → b.sent = cfg.nvlChunk) ∧
  (b.sent = cfg.nvlChunk → Chain.takes p r (b.source,b.limit-1) = true)

def Active (cfg : Inputs) (p : Chain.Streams) (r : R) (x : State) :=
  match x.phase with
  | .loop b | .route b => Sized cfg p r x b b.ordinal
  | .waitCopy b => Sized cfg p r x b (b.ordinal+1)
  | _ => True

variable {cfg : Inputs} {p : Chain.Streams} {r : R} {x y : State} {b : Batch} {e : Event}

private theorem skipOne (data : Faithful cfg p r) (lo : x.rdmaHead b.source ≤ b.ordinal)
    (old : Sized cfg p r x b b.ordinal) (no : cfg.routed b.source b.ordinal = false) :
    Sized cfg p r x b.next b.next.ordinal := by
  refine ⟨?_,old.2⟩
  change ((interval b.source (x.rdmaHead b.source) (b.ordinal+1)).filter
    (Chain.takes p r)).length = b.sent
  rw [more _ lo,List.filter_append,List.length_append,old.1]
  simp [data.bit,no]

private theorem copyOne (data : Faithful cfg p r) (lo : x.rdmaHead b.source ≤ b.ordinal)
    (room : b.sent < cfg.nvlChunk) (old : Sized cfg p r x b b.ordinal)
    (yes : cfg.routed b.source b.ordinal = true) :
    Sized cfg p r (x.selected cfg b) (b.select cfg) (b.ordinal+1) := by
  refine ⟨?_,?_,?_⟩
  · change ((interval b.source (x.rdmaHead b.source) (b.ordinal+1)).filter
      (Chain.takes p r)).length = b.sent+1
    rw [more _ lo,List.filter_append,List.length_append,old.1]
    simp [data.bit,yes]
  · intro lt
    by_cases full : b.sent+1 = cfg.nvlChunk
    · exact full
    · have cut : b.limit < x.rdmaTail b.source := by
        simpa [Batch.select,full,State.selected] using lt
      exact (Nat.ne_of_lt room (old.2.1 cut)).elim
  · intro full
    change b.sent+1 = cfg.nvlChunk at full
    simp [Batch.select,full,data.bit,yes]

private theorem next (data : Faithful cfg p r) (reach : Reached cfg x)
    (edge : Step cfg x e y) (old : Active cfg p r x) : Active cfg p r y := by
  have bounds := (reached_invariant reach).bounds
  cases edge with
  | @poll sample _ _ =>
    by_cases ready : x.pollReady sample
    · simp only [Active,State.polled,ready,↓reduceIte]
      refine ⟨?_,?_,?_⟩
      · simp [interval]
      · intro lt
        simp at lt
      · exact fun full => (Nat.ne_of_gt data.positive full.symm).elim
    · simp [Active,State.polled,ready]
  | @skip b phase no =>
    have ok : BatchBounds x b 1 := by simpa [State.batchBounds,phase] using bounds
    simp only [Active,phase] at old
    exact skipOne data ok.fromHead old no
  | @copy b phase yes =>
    have ok : BatchBounds x b 1 := by simpa [State.batchBounds,phase] using bounds
    have room := (reached_nvl_bounds reach data.positive).2
    simp only [phase] at room
    simp only [Active,phase] at old
    exact copyOne data ok.fromHead room.2 old yes
  | inspect phase _ | waited phase =>
    simp only [Active,phase] at old
    exact old
  | readNvlHead phase _ _ => simp [Active,phase]
  | outer | room | report | publish | retire => trivial

theorem counted (data : Faithful cfg p r) (reach : Reached cfg x) :
    Active cfg p r x := by
  induction reach with
  | initial => trivial
  | step prior edge ih =>
    obtain ⟨_,fired⟩ := edge
    exact next data prior fired ih

theorem rowLegal (data : Faithful cfg p r) (reach : Reached cfg x)
    (phase : x.phase = .loop b) (stop : ¬ b.ordinal < b.limit) (old : S → Nat) :
    Chain.Batch.legal p r cfg.nvlChunk x.nvlPublished (row old x b.source b.limit) := by
  have inv := reached_invariant reach
  have ok : BatchBounds x b 0 := by simpa [State.batchBounds,phase] using inv.bounds
  have exit : b.ordinal = b.limit := by have := ok.cursor; omega
  have active := counted data reach
  have nvl := (reached_nvl_bounds reach data.positive).2
  simp only [Active,phase] at active
  simp only [phase] at nvl
  obtain ⟨⟨tail,_⟩,upper,_⟩ := nvl
  have size : (Chain.Batch.sent p r (row old x b.source b.limit)).length = b.sent := by
    change ((interval b.source (x.rdmaHead b.source) b.limit).filter
      (Chain.takes p r)).length = b.sent
    rw [← exit]
    exact active.1
  unfold Chain.Batch.legal
  dsimp only
  rw [size]
  exact ⟨ok.positive,ok.fromTail,Nat.le_trans (inv.tailBound _) (Nat.le_of_eq (data.size _)),
    upper,tail,active.2⟩

#assert_proof_axioms counted
#assert_proof_axioms rowLegal
#print axioms rowLegal
end Q1.Progress.Output.Evening.Walk
