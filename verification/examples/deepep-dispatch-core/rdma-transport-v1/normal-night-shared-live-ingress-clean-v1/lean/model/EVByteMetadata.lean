import EVIngressLabel
import EVByteSparse

/-! The native metadata takes are completion-only in the original calendar.
    The proof specializes the two-host and cell lift from EVIngressPast
    to a different ingress predicate, retaining all writers and payload takes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open CommVerify.DeepEP.Normal.Chain.Channel (Mem)
open Q1.Progress.Evening (Provider)
open Reference (Parts)
open Entrance Join
open _root_.W2.Stream (Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

private theorem outsideRepack {a : CommVerify.DeepEP.Normal.Chain.Channel}
    {ok : a.Valid} {c : D} {p q : a.Packing} (eq : p = q)
    (j : a.Joint ok c p) (s : D) (x : j.flow.E s)
    (diff : ∀ r i b, x ≠ (j.flow.graph s).take r true i b) :
    ∀ r i b, ByteIndex.repackEvent eq j s x ≠
      ((Original.changePack eq j).flow.graph s).take r true i b := by
  cases eq
  exact diff

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "base0" => W2.Full.fixedGraph u fit h done
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "norm0" => Original.normalized b0 (Entrance.run b0) (standard b0)
local notation "sparse0" => W2PO.Sparse.sparse norm0
local notation "raw0" => W2PO.Sparse.raw parts0
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "init0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "front0" => W2PO.Sparse.front b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "view0" => InPlace.view front0 size0
local notation "op0" => IngressLabel.event u fit h done

private def payloadOrWrite : (raw0).E → Prop
  | ⟨.ingress d c s,x⟩ =>
    let a := (parts0 d c).flow.graph s
    a.p.access x = .write ∨ ∃ r i b, x = a.take r true i b
  | ⟨.queue ..,_⟩ => True

local notation "kept0" => payloadOrWrite u fit h done

private theorem payloadHit (d : D) (r : Reader) (j : (Consumer.plan b0 d).Event r) (b : ByteIx) :
    kept0 ((Parts.capture norm0 d).ingress j b) :=
  Or.inr ⟨r,Capture.index (Consumer.plan b0 d) (r := r) j,b,rfl⟩

private theorem payloadClosed : W2.Full.ClosedSet (sparse0).graph kept0 := by
  refine ⟨((sparse0).past_iff kept0).mpr ⟨?_,?_⟩,?_⟩
  · rintro i j (lt|same) _
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both part a b edge =>
      cases part with
      | ingress d c s => exact False.elim (SourceNative.ingressEmpty u fit h done d c s a b edge)
      | queue d c r => exact True.intro
  · rintro _ _ ⟨d,r,j,b,_,rfl,rfl⟩ _
    exact payloadHit u fit h done d r j b
  rintro ⟨part,x⟩ _ rd
  cases part with
  | ingress d c s =>
    exact Or.inl (((parts0 d c).flow.graph s).consistent.rfIsWrite (r := x) rd)
  | queue d c r => exact True.intro

private def beforeFinish : (base0).source.g.E → Prop :=
  W2PO.Sparse.Split.cells (g := shell0) (cells0).g
    (W2PO.Sparse.Split.pop (g := DeviceView.nextGraph end0 init0 0)
      (W2PO.Sparse.Split.pop (g := (sparse0).graph) kept0))

local notation "kept" => beforeFinish u fit h done

private theorem beforeClosed : W2.Full.ClosedSet (base0).source.g kept := by
  let r0 := W2PO.Sparse.bridge view0 cells0
  let schedule := Overlay.schedule (g := r0.graph)
    (z := (view0).move (W2PO.Device.embed (W2PO.Sparse.top shell0) r0))
    (m := Collate.maps shell0 (cells0).g (cells0).m)
    (W2PO.Device.need (W2PO.Sparse.top shell0) r0 (z := view0) (m := (cells0).m)
      (W2PO.Sparse.cover view0 cells0))
  exact W2.Full.liftC view0 cells0 schedule
    (W2.Full.liftOne (DeviceView.inventory end0 (DeviceView.add end0 init0 0) 1)
      (W2.Full.liftOne (DeviceView.inventory end0 init0 0) (payloadClosed u fit h done)))

private theorem beforeMarked (e : (base0).source.g.E) (t : Nat)
    (mark : W2.Full.Combined base0 e t) : kept e := by
  rcases mark with ⟨⟨d,c,r,row,face⟩,rfl,rfl⟩|⟨_,_,_,_,op,rfl,rfl⟩
  · cases face with
    | hit b => exact payloadHit u fit h done d r ⟨c,row.index⟩ b
    | emit f => exact True.intro
  cases op <;> exact True.intro

theorem metadataLiveIff (p : Posting v) (k : Nat) (d c s : D)
    (r : Reader) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    Live model0 p k (.inl (op0 d c s (.take r false i b))) ↔ v.Finished k := by
  obtain ⟨_,_,_,_,same,_,_⟩ := W2.Rise.usable u fit h done
  let x := op0 d c s (.take r false i b)
  change W2.Full.prefixAt model0 k x ↔ v.Finished k
  rw [same]
  refine ⟨?_,fun stop => .inl stop⟩
  rintro (stop|⟨j,t,path,ev,_⟩)
  · exact stop
  obtain ⟨past,rf⟩ := beforeClosed u fit h done
  have cannot : ¬ kept x := by
    let e := ByteIndex.memEvent u fit h done d c s (.take r false i b)
    change ¬ ((model0).source.g.p.access x = .write ∨
      ∃ r' i' b', e = ((parts0 d c).flow.graph s).take r' true i' b')
    rintro (wr|⟨r',i',b',hit⟩)
    · exact Mem.nw r false i b ((IngressLabel.kind u fit h done d c s (.take r false i b)).symm.trans wr)
    have diff := outsideRepack (Original.packing b0 d c) (((Entrance.run b0) d).run c) s
      (show (((Consumer.plan b0 d).chan c)).Mem s from .take r false i b) (by
        intro a y z eq
        change (show (((Consumer.plan b0 d).chan c)).Mem s from .take r false i b) = .take a true y z at eq
        cases eq)
    exact diff r' i' b' hit
  exact False.elim (cannot (_root_.W2.Mask.backward rf past path (beforeMarked u fit h done j t ev)))

#assert_proof_axioms outsideRepack
#assert_proof_axioms payloadHit
#assert_proof_axioms payloadClosed
#assert_proof_axioms beforeClosed
#assert_proof_axioms beforeMarked
#assert_proof_axioms metadataLiveIff
#print axioms metadataLiveIff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
