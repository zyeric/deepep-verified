import AMOpenRows

/-! Original finite executions. Capture copy and deposit observations
without any Ended witness. A whole original X yields these same facts
on its actual restrictions. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open CommVerify.DeepEP.Normal (F Use XWord)
open CommVerify.EventGraph (Execution Consistent Program)
open EveningC (Read)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Issue Ended Posting Event Place load pack fill pull deposit prefixAt byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 12500000

variable {B : Launch} {v : Pair.Trace B} {k : Nat} {p : Posting v}
    {u : DLayout.SharedInput B} {cold : v.state 0 = Pair.initial B}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "maskX" => _root_.W2.Mask.execution

structure Slice (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (k : Nat) (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) : Prop where
  valid : Consistent (ordered (prefixAt u.bytes cold p k) R) X
  cover : Covers (prefixAt u.bytes cold p k) X.cause
  depends : ∀ i j, Depends p i j → byCut (_root_.W2.Stream.trace u.bytes cold p) k j → X.cause i j

theorem restrict (g : Generates u cold p R)
    (ok : Consistent (ordered (program sch) R) X) (k : Nat) :
    Slice u cold k (AM.restricted R (byCut sch k)) (maskX X (byCut sch k)) := by
  have run := (paths u cold g ok).1
  have cov : Covers (program sch) X.cause :=
    fun i j edge => (generated u cold g i j edge).causal ok
  exact ⟨run.cuts k,cov.mask (byCut sch k),fun i j dep live =>
    ⟨depsInside u cold p dep live,live,(g i j (.inr dep)).causal ok⟩⟩

theorem Slice.ending (s : Slice u cold k R X) (e : Ended v) (lt : e.last < k)
    (a : Use) (b : XWord) (f : F) :
    Path u p (ordered (prefixAt u.bytes cold p k) R) X e a b f :=
  cutPath u cold s.valid s.cover s.depends e lt a b f

structure CopyAt (u : DLayout.SharedInput B) (k : Nat) (p : Posting v)
    (P : Program (Event p) Place Nat) (X : Execution (Event p) Nat)
    (i : Issue v) (f : F) : Prop where
  input : Read P X (load p i f) (pack p i f) (i.word u.bytes f)
  buffer : Read P X (pull p i f) (fill p i f) (i.word u.bytes f)
  inbound : X.cause (load p i f) (fill p i f)
  posted : ∀ sent : p.sent i, p.tick i < k →
    let target := deposit p ⟨i,sent⟩ f
    P.access target = .write ∧ P.writeValue target = X.readValue (pull p i f) ∧
      X.cause (pull p i f) target

theorem Slice.copy (s : Slice u cold k R X) (i : Issue v) (early : i.start < k) (f : F) :
    CopyAt u k p (ordered (prefixAt u.bytes cold p k) R) X i f := by
  have rd := cutReads u cold s.valid s.cover
  obtain ⟨land,put,get⟩ := _root_.W2.Stream.live (n := k) u.bytes cold p i f
  have first := rd _ (land.mpr early)
  change Read _ X (load p i f) (pack p i f) ((sch).value (pack p i f)) at first
  rw [_root_.W2.Stream.loadData] at first
  have next := rd _ (get.mpr early)
  refine ⟨first,next,s.depends _ _ (.input i f)
    (_root_.W2.Mask.wr.mp (put.mpr early)).1,?_⟩
  intro sent lt
  let x : p.Written := ⟨i,sent⟩
  have write := (_root_.W2.Stream.posted (n := k) u.bytes cold p x f).mpr lt
  exact ⟨write,next.loaded.symm,s.depends _ _ (.post x f) (_root_.W2.Mask.wr.mp write).1⟩

/-- No assumption of a coherent global extension of the finite X.
Direct retention of the generating links suffices at this cut. -/
theorem finiteSlice (direct : ∀ i j, links u cold p i j → R i j)
    (ok : Consistent (_root_.W2.Mask.program (ordered (program sch) R) (byCut sch k)) X) :
    Slice u cold k (AM.restricted R (byCut sch k)) X := by
  have cov : Covers (_root_.W2.Mask.program (program sch) (byCut sch k)) X.cause := by
    apply basis_cause ((Clocked.serial sch).mask (byCut sch k))
      ((trace_ranked u.bytes cold p).mask (byCut sch k)) (R := AM.restricted R (byCut sch k)) _ ok
    intro i j pair
    rw [← basis_cut] at pair
    exact ⟨pair.1,pair.2.1,direct i j (.inl pair.2.2)⟩
  exact ⟨ok,cov,fun i j d live =>
    ok.programOrderCausal ⟨depsInside u cold p d live,live,direct i j (.inr d)⟩⟩

#assert_proof_axioms restrict
#assert_proof_axioms Slice.ending
#assert_proof_axioms Slice.copy
#assert_proof_axioms finiteSlice
#print axioms restrict
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
