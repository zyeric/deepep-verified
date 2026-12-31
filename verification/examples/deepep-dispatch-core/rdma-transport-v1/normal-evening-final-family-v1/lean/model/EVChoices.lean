import EVChoose
import EVChangeRead
import EVNativeAlternatives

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

/-- An independent cut execution is not assumed to preserve a prefix
or derived from one distinguished extension. -/
def MayRead (p : Posting v) (f : Checks p → (model0).source.g.E)
    (k : Nat) (r w : Carrier model0 p) (a : Nat) :=
  let P := cutP (added model0 p (Join.guarded u h.cold p n) f) (Live model0 p k)
  ∃ Z, Consistent P Z ∧ Enforces u fit h done p f k Z ∧
    Z.readsFrom r = w ∧ Z.readValue r = a

theorem possible {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {r : Carrier model0 p} (rd : (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)).access r = .read)
    (w : Carrier model0 p) (a : Nat) :
    let P := cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)
    MayRead u fit h done p H k r w a ↔
      P.access w = .write ∧ P.address w = P.address r ∧ P.writeValue w = a ∧
        (visible0 r → w = Y.readsFrom r) := by
  intro P
  constructor
  · rintro ⟨Z,ok,edges,rfl,rfl⟩
    exact ⟨ok.rfIsWrite rd,ok.rfSameAddress rd,(ok.valueAgreement rd).symm,
      fun yes => ((readBack u fit h done fixed0 g ok edges).2 r yes rd).1⟩
  rintro ⟨wr,loc,rfl,regular⟩
  by_cases seen : visible0 r
  · have same := regular seen
    rw [same]
    exact ⟨_,g.actual.restriction k,owns u fit h done g k,rfl,
      (g.actual.restriction k).valueAgreement rd⟩
  have quiet := inertAt u fit h done g k r rd seen
  obtain ⟨Z,ok,ca,_,rf,val,_⟩ :=
    changeRead (g.actual.restriction k) rd wr loc quiet.1 quiet.2
  refine ⟨Z,ok,?_,rf,val⟩
  intro i j need
  rw [ca]
  exact owns u fit h done g k i j need

/-- A real Visit provides an active byte read. A second, distinct
writer at that address can be made its source in a consistent comparison
execution of the final cut, under the full ordering contract. -/
theorem byteException {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) {d : D} (x : Visit v d n) :
    let P := cutP (added model0 p (Join.guarded u h.cold p n) H) (msk n)
    let X := cutY Y (msk n)
    ∃ r w, ¬ visible0 r ∧ P.access r = .read ∧ P.initializes w ∧
      X.coherence w (X.readsFrom r) ∧
      ∃ Z, Consistent P Z ∧ Enforces u fit h done p H n Z ∧
        Z.cause = X.cause ∧ Z.coherence = X.coherence ∧ Z.readsFrom r = w ∧
        Z.readsFrom r ≠ X.readsFrom r ∧ Z.readValue r = P.writeValue w ∧
        ∀ i, i ≠ r → Z.readsFrom i = X.readsFrom i ∧ Z.readValue i = X.readValue i := by
  intro P X
  obtain ⟨a,b,out,typed,_,init,order,_⟩ := visitCompetition u fit h done x
  let r : Carrier model0 p := .inl a
  let w : Carrier model0 p := .inl b
  have all := (g.full n).mpr (Nat.le_refl _)
  have read : P.access r = .read := _root_.W2.Mask.rd.mpr ⟨all _,typed⟩
  have old := g.actual.restriction n
  have co : X.coherence w (X.readsFrom r) := by
    refine ⟨all _,all _,?_⟩
    change Y.coherence (.inl b) (Y.readsFrom (.inl a))
    rw [(g.actual.physicalData a).1]
    exact (g.actual.physicalCo b _).mpr order
  have write := old.coherenceTyped co
  have quiet := inertAt u fit h done g n r read out
  obtain ⟨Z,ok,ca,same,rf,val,aside⟩ := changeRead old read write.1
    (write.2.2.trans (old.rfSameAddress read)) quiet.1 quiet.2
  refine ⟨r,w,out,read,⟨all _,init⟩,co,Z,ok,?_,ca,same,rf,?_,val,aside⟩
  · intro i j need
    rw [ca]
    exact owns u fit h done g n i j need
  intro clash
  have eq : w = X.readsFrom r := rf.symm.trans clash
  exact old.coherenceIrrefl _ (eq ▸ co : X.coherence (X.readsFrom r) (X.readsFrom r))

#assert_proof_axioms possible
#assert_proof_axioms byteException
#print axioms byteException
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
