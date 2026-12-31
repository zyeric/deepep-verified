import EVFreePath
import EVFreeWriter
import EVFreeCore

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open EveningC (Read readOf)
open EveningC.SerialCut (prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 720000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t k : Nat}


variable {i j : Event p} {r0 w w' : Carrier z p} {Z : Execution (Carrier z p) Nat}
local notation "rule" => Join.guarded u h.cold p m
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "PG" => added z p rule H
local notation "PC" => _root_.W2.Mask.program PG (Live z p k)
local notation "YC" => _root_.W2.Mask.execution Y (Live z p k)
local notation "base" => EveningC.SerialCut.program sch

/-- The reference RF supplies an address class only. Consistency of a
new execution forces its live reads even when its other causes change. -/
theorem freeDataFrom (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z) (hit : Match z p i r0)
    (live : Live z p k r0) (rd : (PG).access r0 = .read)
    (x : Visit v d m) (t : Direct.Stage)
    (src : Y.readsFrom r0 = .inl ((z.source.m d).writer x.row t)) :
    Z.readsFrom r0 = Y.readsFrom r0 ∧ Z.readValue r0 = Y.readValue r0 ∧
      Z.cause (Y.readsFrom r0) r0 := by
  apply forcedByOrder fixed0 g ok
    (fun left right pair => Definite.conflictCause g ok left right pair.2 pair.1) hit live rd
  intro w wr eq
  rw [src] at eq ⊢
  cases w with
  | inr y =>
    change CommVerify.EventGraph.Access.read = .write at wr
    contradiction
  | inl e =>
    by_cases init : z.source.g.p.initializes e
    · have typed := g.actual.valid.rfIsWrite rd
      rw [src] at typed
      let port : Channel.Port v m := ⟨d,x,.data t⟩
      exact .inr ⟨init,Definite.imageWriteRegular (z := z) (p := p)
        (Channel.Image.wr port) typed⟩
    obtain ⟨j,map0⟩ := Definite.dataWriterCovered z p x t e wr eq init
    exact .inl ⟨j,map0⟩

theorem freeData (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z) (x : Visit v d m) (t : Direct.Stage)
    (live : Live z p k (.inl ((z.source.m d).read x.row t))) :
    let r : Carrier z p := .inl ((z.source.m d).read x.row t)
    let w : Carrier z p := .inl ((z.source.m d).writer x.row t)
    Z.readsFrom r = w ∧ Z.readValue r = Y.readValue r ∧ Z.cause w r := by
  let port : Channel.Port v m := ⟨d,x,.data t⟩
  have src : Y.readsFrom (.inl ((z.source.m d).read x.row t)) = .inl ((z.source.m d).writer x.row t) :=
    (joinedValues g d x.row).source t
  have now := freeDataFrom fixed0 g ok (i := port.rd p)
    (r0 := .inl ((z.source.m d).read x.row t)) (Channel.Image.rd port)
    live (readDevice x t z.source).read x t src
  rw [src] at now
  exact now

theorem freeCheck (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z) (a : Checks p) (live : Live z p k (.inr a)) :
    Read PC Z (.inr a) (.inl (H a)) ((Join.witness z p).readValue a.val) := by
  have old := Join.checkRead g.actual fixed0 g.binds g.run a
  obtain ⟨d,x,store,_⟩ := checkStore fixed0 g.binds g.run a
  have src := old.source.trans (congrArg Sum.inl store)
  have now := freeDataFrom fixed0 g ok (i := a.val) (r0 := .inr a) rfl live rfl x (.rdma .mask) src
  have cause := now.2.2
  rw [old.source] at cause
  exact readOf ok (_root_.W2.Mask.rd.mpr ⟨live,rfl⟩) cause (now.1.trans old.source)
    (now.2.1.trans old.loaded)

#assert_proof_axioms freeDataFrom
#assert_proof_axioms freeData
#assert_proof_axioms freeCheck
#print axioms freeCheck
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
