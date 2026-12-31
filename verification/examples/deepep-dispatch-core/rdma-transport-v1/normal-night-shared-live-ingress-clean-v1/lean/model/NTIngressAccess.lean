import NTInspect

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess

open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join

set_option maxRecDepth 65536
set_option maxHeartbeats 240000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "z0" => W2.Rise.model u fit h done
local notation "b0" => channels u h done fit
local notation "op0" => IngressLabel.event u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "parts0" => Original.parts b0 (Entrance.run b0)

variable {p : Posting v}

private theorem repackTake {ch : CommVerify.DeepEP.Normal.Chain.Channel} {valid : ch.Valid}
    {c : D} {p p' : ch.Packing} (eq : p = p') (j : ch.Joint valid c p)
    (s : D) (r : Reader) (i : ch.T s) (b : ByteIx) :
    ByteIndex.repackEvent eq j s ((j.flow.graph s).take r true i b) =
      ((Original.changePack eq j).flow.graph s).take r true i b := by
  cases eq
  rfl

/-- Every physical byte of the selected packet enters exactly at the
    copy tick in the model calendar, including the padding bytes. -/
theorem selectedByte {H : Checks p → (z0).source.g.E} {Y : Execution (Carrier z0 p) Nat}
    (g : Join.Recorded z0 p H Y) {d : D} (a : Visit v d n)
    (j : (Consumer.plan b0 d).Event a.row.r)
    (linked : DLayout.RowLink v n d a.row.r (Consumer.plan b0 d) a.row.item j)
    (b : ByteIx) :
    let s := (Capture.origin (Consumer.plan b0 d) j).1
    let i := Capture.index (Consumer.plan b0 d) j
    let x : Carrier z0 p := .inl (op0 d j.1 s (.take a.row.r true i b))
    let w : Carrier z0 p := .inl (op0 d j.1 s (.put i b))
    (∀ k, (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access x = .read ↔ a.clock.copy < k) ∧
    (∀ k, a.clock.copy < k →
      (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access w = .write ∧ (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).address w = (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).address x ∧
        (maskX Y (Live z0 p k)).readsFrom x = w ∧ (maskX Y (Live z0 p k)).readValue x = (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).writeValue w) ∧
    (BytePath z0 p H Y a b ↔ b.val < 1576) := by
  intro s i x w
  obtain ⟨_,_,_,cuts,_,_,_⟩ := W2.Rise.usable u fit h done
  have label := W2PO.Sparse.Window.allHits z0 d j.1 a.row.r j.2 b
  have eventEq : ((z0).placed.received d).ingress j b = op0 d j.1 s (.take a.row.r true i b) := by
    change ByteIndex.embed u fit h done d j.1 s
      (((parts0 d j.1).flow.graph s).take a.row.r true i b) =
      ByteIndex.embed u fit h done d j.1 s
        (ByteIndex.memEvent u fit h done d j.1 s (.take a.row.r true i b))
    exact congrArg (ByteIndex.embed u fit h done d j.1 s)
      (repackTake (Original.packing b0 d j.1) (((Entrance.run b0) d).run j.1)
        s a.row.r i b).symm
  have seen := cuts.family.exactAt _ _ (.inl label)
  have tick := (Provided.anchor (b0 d) a.line linked.matched).1 b
  have time (k : Nat) : Live z0 p k x ↔ a.clock.copy < k := by
    change W2.Full.prefixAt z0 k (op0 d j.1 s (.take a.row.r true i b)) ↔ _
    rw [← eventEq, seen k, (z0).placed.anchored d j.1]
    exact iff_of_eq (congrArg (fun f : Nat => f < k) tick)
  have on : ((Consumer.plan b0 d).chan j.1).needed a.row.r s i b true :=
    ((((Consumer.plan b0 d).valid j.1).route a.row.r).position j.2).2.1
  have access (k : Nat) : (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access x = .read ↔ a.clock.copy < k :=
    (ByteFace.present u fit h done p H k d j.1 s a.row.r true i b).trans
      ⟨fun both => (time k).mp both.1,fun copy => ⟨(time k).mpr copy,on⟩⟩
  exact ⟨access,fun k after => backsTake u fit h done g k d j.1 s a.row.r true i b ((access k).mpr after),
    bytePath a g b⟩

#assert_proof_axioms repackTake
#assert_proof_axioms selectedByte

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess
