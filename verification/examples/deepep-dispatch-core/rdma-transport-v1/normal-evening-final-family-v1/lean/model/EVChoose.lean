import EVAlternative
import EVPlain

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 850000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}

/-- All plain, unordered observations on the complement can change
together. Coherence and cause are preserved as functions. -/
theorem chooseReads {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {seen : E → Prop} (ok : Consistent P X)
    (inert : ∀ r, P.access r = .read → ¬ seen r →
      ¬ P.acquire r ∧
        ∀ w, P.access w = .write → P.address w = P.address r →
          ¬ X.cause w r ∧ ¬ X.cause r w)
    (source : E → E) (data : E → Nat)
    (allowed : ∀ r, P.access r = .read →
      P.access (source r) = .write ∧ P.address (source r) = P.address r ∧
      data r = P.writeValue (source r) ∧ (seen r → source r = X.readsFrom r)) :
    Consistent P { X with readsFrom := source, readValue := data } := by
  refine ⟨fun rd => (allowed _ rd).1,fun rd => (allowed _ rd).2.1,
    fun rd => (allowed _ rd).2.2.1,ok.programOrderCausal,?_,ok.causeTrans,ok.causeIrrefl,
    ok.coherenceTyped,ok.coherenceTrans,ok.coherenceIrrefl,ok.coherenceTotal,
    ok.causalWritesCoherent,ok.initializationCoherent,?_⟩
  · intro r rd rel acq sc
    have yes : seen r := Classical.byContradiction fun no => (inert r rd no).1 acq
    have step := (allowed r rd).2.2.2 yes
    have con := ok.directSyncCausal rd
    rw [← step] at con
    exact con rel acq sc
  intro i j edge reverse
  cases reverse with
  | readsFrom rd =>
    change X.cause i (source i) at edge
    obtain ⟨wr,loc,_,eq⟩ := allowed i rd
    by_cases yes : seen i
    · rw [eq yes] at edge
      exact ok.noFutureSource rd edge rfl
    exact ((inert i rd yes).2 _ wr loc).2 edge
  | fromRead rd after =>
    change X.coherence (source j) i at after
    obtain ⟨_,loc,_,eq⟩ := allowed j rd
    by_cases yes : seen j
    · rw [eq yes] at after
      exact ok.noOlderSource rd edge after
    obtain ⟨_,wr,same⟩ := ok.coherenceTyped after
    exact ((inert j rd yes).2 i wr (same.symm.trans loc)).1 edge

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "norm0" => Original.normalized b0 (Entrance.run b0) (standard b0)
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "first0" => DeviceView.inventory end0 initial0 0
local notation "last0" => DeviceView.inventory end0 (DeviceView.add end0 initial0 0) 1
local notation "sparse0" => W2PO.Sparse.sparse norm0

local notation "msk" => Live model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "visible0" => Joined model0 p (Exposed u fit h done)
local notation "rank0" => W2.Full.rank fit h done cells0

theorem inertAt {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) (k : Nat)
    (r : Carrier model0 p) (_rd : (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)).access r = .read) (outside : ¬ visible0 r) :
    ¬ (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)).acquire r ∧ ∀ w, (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)).access w = .write →
      (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)).address w = (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)).address r →
      ¬ (cutY Y (msk k)).cause w r ∧ ¬ (cutY Y (msk k)).cause r w := by
  cases r with
  | inr x => exact False.elim (outside True.intro)
  | inl e =>
    refine ⟨fun a => plainNative u fit h done outside a.2,?_⟩
    intro w _ same
    have no : ¬ visible0 w := fun x => outside ((keyAddress u fit h done g w (.inl e) same).mp x)
    cases w with
    | inr x => exact False.elim (no True.intro)
    | inl f =>
      have last := (nativeOrder u fit h done).target
      exact ⟨fun edge => outside (last f e ((g.actual.physical f e).mp edge.2.2)),
        fun edge => no (last e f ((g.actual.physical e f).mp edge.2.2))⟩

/-- Complete characterization of all read functions on this program.
No condition at all is placed on the functions at nonreads. -/
theorem spectrum {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (rf : Carrier model0 p → Carrier model0 p) (val : Carrier model0 p → Nat) :
    let P := cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)
    (∃ Z, Consistent P Z ∧ Enforces u fit h done p H k Z ∧
      Z.readsFrom = rf ∧ Z.readValue = val) ↔
    (∀ r, P.access r = .read → P.access (rf r) = .write ∧ P.address (rf r) = P.address r ∧
      val r = P.writeValue (rf r) ∧ (visible0 r → rf r = Y.readsFrom r)) := by
  intro P
  let X := cutY Y (msk k)
  constructor
  · rintro ⟨Z,ok,edges,rfl,rfl⟩ r rd
    exact ⟨ok.rfIsWrite rd,ok.rfSameAddress rd,ok.valueAgreement rd,
      fun yes => ((readBack u fit h done fixed0 g ok edges).2 r yes rd).1⟩
  intro choices
  exact ⟨{ X with readsFrom := rf, readValue := val },
    chooseReads (g.actual.restriction k) (inertAt u fit h done g k) rf val choices,
    owns u fit h done g k,rfl,rfl⟩

#assert_proof_axioms chooseReads
#assert_proof_axioms inertAt
#assert_proof_axioms spectrum
#print axioms spectrum
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
