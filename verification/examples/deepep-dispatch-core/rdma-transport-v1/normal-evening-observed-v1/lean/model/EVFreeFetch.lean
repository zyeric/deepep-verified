import EVFetchRF
import PMPrune

/-! Full canonical devices have exactly two writes at a delivered queue
address. Retaining the two original orders except for one incoming cone
allows the same read to take the actual zero initialization instead.
All other observations and all completion gates stay fixed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open EveningC (Read readOf)
set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

section Generic
variable {E A : Type} {P : Program E A Nat} {Y : Execution E Nat} {r out prior : E}

theorem FetchPair.switch (pair : FetchPair P r out prior) (ok : Consistent P Y)
    (before : Y.cause prior out) (actual : Y.cause out r) :
    let X := Prune.incoming Y out r
    Consistent P X ∧ X.readsFrom r = out ∧ ¬ X.cause out r ∧ X.cause prior r ∧
      Selectable P X r prior := by
  intro X
  have valid : Consistent P X := by
    apply (Prune.exactCut ok).mpr
    rintro i (po|sync)
    · exact False.elim (pair.site.first i po)
    exact False.elim (pair.site.plain sync.2.2.2.1)
  have earlier : X.cause prior r := by
    refine ⟨ok.causeTrans before actual,?_⟩
    rintro _ (eq|later)
    · exact pair.diff eq
    exact ok.causeIrrefl _ (ok.causeTrans before later)
  have gone : ¬ X.cause out r := Prune.gone Y out r
  have old := (pair.sources ok).resolve_left fun rf => pair.notAfter ok rf actual
  exact ⟨valid,old,gone,earlier,(pair.priorIff valid).mpr
    ⟨gone,fun back => valid.causeIrrefl _ (valid.causeTrans earlier back)⟩⟩

end Generic

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v} {d : D}
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

section Canonical
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "full0" a:arg => added model0 p (Join.guarded u h.cold p n) a

theorem queuePair {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (x : Visit v d n) (f : F) :
    ∃ prior, FetchPair (full0 H) (.inl (queueRead model0 x.row f))
      (emitter model0 p x f) prior ∧ Y.cause prior (emitter model0 p x f) := by
  have site := queueSite u fit h done H x f
  obtain ⟨prior,wr,init,same,value,only⟩ := site.zero
  have full := Join.fullProgram fixed0 p (Join.guarded u h.cold p n) H Y (Nat.le_refl n)
  have field := fieldAt fixed0 g x f
  have stores := field.physical n
  unfold Written at stores
  rw [full.1] at stores
  have out := (stores (emitter model0 p x f)).mpr ⟨x.line.ended,rfl⟩
  have addr := (Join.deviceRead g.actual (queueNames model0 x.row f).2.1).same
  have pair : FetchPair (full0 H) (.inl (queueRead model0 x.row f))
      (emitter model0 p x f) prior := by
    refine ⟨site,out.1,out.2.1,addr,wr,init,same,value,?_⟩
    intro i typed loc
    by_cases yes : (full0 H).initializes i
    · exact .inl (only i yes loc)
    exact .inr ((stores i).mp ⟨typed,yes,loc.trans (addr.symm.trans out.2.2)⟩).2
  have regular := regularAt u fit h done fixed0 g n
  rw [full.1,full.2] at regular
  refine ⟨prior,pair,regular.writes _ _ ?_ (pair.earlier g.actual.valid)⟩
  change Exposed u fit h done (((model0).source.m d).writer x.row (.output f))
  unfold Exposed
  rw [SourceCells.outputRank u fit h done d x.row f]
  decide

/-- At any active cut, apply the fixed-cause, fixed-coherence choice
tests and the two RF uniqueness tests directly to this pair. -/
theorem cutQueuePair {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (x : Visit v d n) (f : F) (le : n ≤ k) :
    ∃ prior, FetchPair (cutP (full0 H) (Live model0 p k)) (.inl (queueRead model0 x.row f))
      (emitter model0 p x f) prior ∧ Y.cause prior (emitter model0 p x f) := by
  rw [(Join.fullProgram fixed0 p (Join.guarded u h.cold p n) H Y le).1]
  exact queuePair u fit h done fixed0 g x f
end Canonical

section Contrast
variable {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
local notation "code0" => added z p (Join.guarded u h.cold p n) H

def QueueContrast (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d n) (f : F) (a : Nat) : Prop :=
  let P := added z p (Join.guarded u h.cold p n) H
  let out := emitter z p x f
  let r : Carrier z p := .inl (queueRead z x.row f)
  let host : Carrier z p := .inl (DHost.sample (z.observers.host d) x.row f)
  let X := Prune.incoming Y out r
  ∃ prior, FetchPair P r out prior ∧ Read P Y r out a ∧
    Consistent P X ∧ X.readsFrom r = out ∧ X.readValue r = a ∧ ¬ X.cause out r ∧
    ∃ Z, Consistent P Z ∧ Z.cause = X.cause ∧ Z.coherence = Y.coherence ∧
      Read P Z r prior 0 ∧ Z.readsFrom r ≠ Y.readsFrom r ∧ ¬ Join.Recorded z p H Z ∧
      (∀ i, i ≠ r → Z.readsFrom i = Y.readsFrom i ∧ Z.readValue i = Y.readValue i) ∧
      (∀ i j, j ≠ r → (Z.cause i j ↔ Y.cause i j)) ∧
      ∀ k, let Pk := cutP P (Live z p k)
           let Zk := cutY Z (Live z p k)
           Consistent Pk Zk ∧
           (Read Pk Zk host out a ↔ n ≤ k) ∧ (Read Pk Zk r prior 0 ↔ n ≤ k)

theorem contrastOfPair (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (x : Visit v d n) (f : F) {prior : Carrier z p}
    (pair : FetchPair (code0) (.inl (queueRead z x.row f)) (emitter z p x f) prior)
    (before : Y.cause prior (emitter z p x f)) : QueueContrast z p H Y x f (resultWord u x f) := by
  let out := emitter z p x f
  let r : Carrier z p := .inl (queueRead z x.row f)
  let host : Carrier z p := .inl (DHost.sample (z.observers.host d) x.row f)
  have field := fieldAt fixed0 g x f
  have ne : host ≠ r := fun eq => field.readers (Sum.inl.inj eq)
  have full := Join.fullProgram fixed0 p (Join.guarded u h.cold p n) H Y (Nat.le_refl n)
  have reports := field.readback n out (resultWord u x f)
  have target := reports.2.mpr ⟨Nat.le_refl _,rfl,rfl⟩
  have sample := reports.1.mpr ⟨Nat.le_refl _,rfl,rfl⟩
  rw [full.1, full.2] at target sample
  have gate (k : Nat) : Live z p k r ↔ n ≤ k := by
    have real := (field.readback k out (resultWord u x f)).2
    exact (retained_iff (g.actual.restriction k) target).symm.trans
      (real.trans ⟨And.left,fun le => ⟨le,rfl,rfl⟩⟩)
  have hostGate (k : Nat) : Live z p k host ↔ n ≤ k := by
    have real := (field.readback k out (resultWord u x f)).1
    exact (retained_iff (g.actual.restriction k) sample).symm.trans
      (real.trans ⟨And.left,fun le => ⟨le,rfl,rfl⟩⟩)
  obtain ⟨weaker,still,gone,old,Z,valid,order,co,rf,value,rest⟩ :=
    pair.switch g.actual.valid before target.earlier
  have previous : Read (code0) Z r prior 0 :=
    readOf valid target.read (show Z.cause prior r by rw [order]; exact old) rf
      (value.trans pair.value)
  have unchanged (i j : Carrier z p) (diff : j ≠ r) : Z.cause i j ↔ Y.cause i j := by
    rw [order]
    exact Prune.unchanged diff
  have sampled : Read (code0) Z host out (resultWord u x f) :=
    readOf valid sample.read ((unchanged _ _ ne).mpr sample.earlier)
      ((rest _ ne).1.trans sample.source) ((rest _ ne).2.trans sample.loaded)
  have different : Z.readsFrom r ≠ Y.readsFrom r := fun eq =>
    pair.diff (rf.symm.trans (eq.trans target.source))
  refine ⟨prior,pair,target,weaker,still,target.loaded,gone,Z,valid,order,co,
    previous,different,?_,rest,unchanged,?_⟩
  · intro also
    exact different ((also.actual.physicalData _).1.trans (g.actual.physicalData _).1.symm)
  intro k Pk Zk
  have cut : Consistent Pk Zk := by
    apply (_root_.W2.Mask.exactRestriction valid).mpr
    intro i live rd
    by_cases same : i = r
    · subst i
      exact (Join.full_iff fixed0 p k).mpr ((gate k).mp live) _
    rw [(rest i same).1]
    exact ((_root_.W2.Mask.exactRestriction g.actual.valid).mp (g.actual.restriction k)) i live rd
  exact ⟨cut,(retained_iff cut sampled).trans (hostGate k),
    (retained_iff cut previous).trans (gate k)⟩

end Contrast

section Canonical
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done

theorem queueContrast {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (x : Visit v d n) (f : F) : QueueContrast model0 p H Y x f (resultWord u x f) := by
  obtain ⟨_,pair,before⟩ := queuePair u fit h done fixed0 g x f
  exact contrastOfPair fixed0 g x f pair before
end Canonical

open Independent (good fits)
local notation "p0" => Posting.now good

/-- Different values on the actual x field and equal values on the
domain field of the same visit. The two variations use distinct Zs. -/
theorem fetchClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Online.packed good m = (m,.accepted) ∧
      ∃ H Y, Join.Recorded z p0 H Y ∧ ∃ x : Visit good 0 m,
        x.row.r = 1 ∧ originKey x = (0,6) ∧
        QueueContrast z p0 H Y x (.x 7) 26 ∧ QueueContrast z p0 H Y x .domain 0 := by
  obtain ⟨m,h,first,strong,accepted,answer,H,Y,g,_⟩ := recordedClient
  have packed := (g.run.terminal m (Nat.le_refl _)).2.2 0 1 0 6 (.x 7)
  obtain ⟨j,cell⟩ := (packed.2 26).mpr answer
  have key := ((table_iff strong.fixed g m 0 1 0 6 j (.x 7) 26).mp cell).1
  obtain ⟨x,rank,origin,_,row⟩ := (indexed_iff strong.fixed g 0 1 0 6 j).mp key
  have value := (row.fields (.x 7)).answer
  rw [rank,origin] at value
  have a : resultWord Independent.payload x (.x 7) = 26 := Option.some.inj (value.symm.trans answer)
  have b : resultWord Independent.payload x .domain = 0 := by
    change (originKey x).1.val = 0
    exact congrArg (fun q : S × Nat => q.1.val) origin
  refine ⟨m,h,first,accepted,H,Y,g,x,rank,origin,?_,?_⟩
  · simpa only [a] using queueContrast Independent.payload fits h first.1 strong.fixed g x (.x 7)
  simpa only [b] using queueContrast Independent.payload fits h first.1 strong.fixed g x .domain

#assert_proof_axioms FetchPair.switch
#assert_proof_axioms queuePair
#assert_proof_axioms cutQueuePair
#assert_proof_axioms contrastOfPair
#assert_proof_axioms queueContrast
#assert_proof_axioms fetchClient
#print axioms fetchClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
