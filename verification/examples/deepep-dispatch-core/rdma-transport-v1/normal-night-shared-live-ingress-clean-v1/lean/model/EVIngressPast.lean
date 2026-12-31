import EVByteSparse
import EVIngressLabel

/-! A completion-only native initializer witnesses the failure of past
closure for the ticket extension on the original mask. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressPast
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader Walk)
open CommVerify.DeepEP.Normal.Chain.Channel (Mem)
open Q1.Progress.Evening (Provider)
open Reference (Parts Component)
open Entrance Join
open _root_.W2.Stream (Posting)
open _root_.W2.Mask (Past backward exactRestriction)
set_option maxRecDepth 65536
set_option maxHeartbeats 680000

section Repack
variable {a : CommVerify.DeepEP.Normal.Chain.Channel} {ok : a.Valid} {c : D}
    {p q : a.Packing} (eq : p = q) (j : a.Joint ok c p) (s : D)

private theorem repackSourceNotInitial
    (native : let g := j.flow.graph s
      ∀ x, g.p.access x = .read → ¬ g.p.initializes (g.x.readsFrom x)) :
    let g := (Original.changePack eq j).flow.graph s
    ∀ x, g.p.access x = .read → ¬ g.p.initializes (g.x.readsFrom x) := by
  cases eq
  exact native

private theorem repackTakeNotInitial (r : Reader) (i : a.T s) (b : ByteIx)
    (native : ¬ (j.flow.graph s).p.initializes ((j.flow.graph s).take r true i b)) :
    let g := (Original.changePack eq j).flow.graph s
    ¬ g.p.initializes (g.take r true i b) := by
  cases eq
  exact native
end Repack

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "fixed0" => W2.Full.fixedGraph u fit h done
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

private def beforeHost : (raw0).E → Prop
  | ⟨.ingress d c s,x⟩ => ¬ (Parts.family parts0 (.ingress d c s)).p.initializes x
  | ⟨.queue ..,_⟩ => True

local notation "kept0" => beforeHost u fit h done

private theorem sourceNotInitial (d c s : D) :
    let g := (parts0 d c).flow.graph s
    ∀ x, g.p.access x = .read → ¬ g.p.initializes (g.x.readsFrom x) := by
  apply repackSourceNotInitial (Original.packing b0 d c) (((Entrance.run b0) d).run c) s
  intro g0 x rd
  change Mem.kind x = .read at rd
  cases x with
  | old a => cases rd
  | put i b => cases rd
  | take r data i b => exact fun bad => bad

private theorem keepsHit (d : D) (r : Reader) (j : (Consumer.plan b0 d).Event r) (b : ByteIx) :
    kept0 ((Parts.capture norm0 d).ingress j b) := by
  let s := (Capture.origin (Consumer.plan b0 d) (r := r) j).1
  let i := Capture.index (Consumer.plan b0 d) (r := r) j
  change ¬ ((parts0 d j.1).flow.graph s).p.initializes
    (((parts0 d j.1).flow.graph s).take r true i b)
  exact repackTakeNotInitial (Original.packing b0 d j.1) (((Entrance.run b0) d).run j.1) s
    r i b (fun bad => bad)

private theorem sparseClosed : W2.Full.ClosedSet (sparse0).graph kept0 := by
  refine ⟨((sparse0).past_iff kept0).mpr ⟨?_,?_⟩,?_⟩
  · rintro i j (lt|same) _
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both part a b edge =>
      cases part with
      | ingress d c s => exact False.elim (SourceNative.ingressEmpty u fit h done d c s a b edge)
      | queue d c r => exact True.intro
  · rintro _ _ ⟨d,r,j,b,_,rfl,rfl⟩ _
    exact keepsHit u fit h done d r j b
  rintro ⟨part,x⟩ _ rd
  cases part with
  | ingress d c s => exact sourceNotInitial u fit h done d c s x rd
  | queue d c r => exact True.intro

private def interior : (fixed0).source.g.E → Prop :=
  W2PO.Sparse.Split.cells (g := shell0) (cells0).g
    (W2PO.Sparse.Split.pop (g := DeviceView.nextGraph end0 init0 0)
      (W2PO.Sparse.Split.pop (g := (sparse0).graph) kept0))

local notation "kept" => interior u fit h done

private theorem interiorClosed : W2.Full.ClosedSet (fixed0).source.g kept := by
  let r0 := W2PO.Sparse.bridge view0 cells0
  let schedule := Overlay.schedule (g := r0.graph)
    (z := (view0).move (W2PO.Device.embed (W2PO.Sparse.top shell0) r0))
    (m := Collate.maps shell0 (cells0).g (cells0).m)
    (W2PO.Device.need (W2PO.Sparse.top shell0) r0 (z := view0) (m := (cells0).m)
      (W2PO.Sparse.cover view0 cells0))
  exact W2.Full.liftC view0 cells0 schedule
    (W2.Full.liftOne (DeviceView.inventory end0 (DeviceView.add end0 init0 0) 1)
      (W2.Full.liftOne (DeviceView.inventory end0 init0 0) (sparseClosed u fit h done)))

private theorem keepsMarked (e : (fixed0).source.g.E) (t : Nat)
    (mark : W2.Full.Combined fixed0 e t) : kept e := by
  rcases mark with ⟨⟨d,c,r,row,face⟩,rfl,rfl⟩|⟨_,_,_,_,op,rfl,rfl⟩
  · cases face with
    | hit b => exact keepsHit u fit h done d r ⟨c,row.index⟩ b
    | emit f => exact True.intro
  cases op <;> exact True.intro

/-- An original ingress initializer belongs to the old mask exactly at
completed cuts. Label ancestry is computed in the original execution. -/
theorem oldLiveIff (p : Posting v) (k : Nat) (d c s : D) (addr : Nat) :
    Live model0 p k (.inl (op0 d c s (.old addr))) ↔ v.Finished k := by
  obtain ⟨_,_,_,_,same,_,_⟩ := W2.Rise.usable u fit h done
  let x := op0 d c s (.old addr)
  change W2.Full.prefixAt model0 k x ↔ v.Finished k
  rw [same]
  refine ⟨?_,fun stop => .inl stop⟩
  rintro (stop|⟨j,t,path,ev,_⟩)
  · exact stop
  obtain ⟨past,rf⟩ := interiorClosed u fit h done
  have cannot : ¬ kept x := by
    intro notInit
    change ¬ (model0).source.g.p.initializes x at notInit
    exact notInit ((IngressLabel.initializes u fit h done d c s (.old addr)).mpr True.intro)
  exact False.elim (cannot (backward rf past path (keepsMarked u fit h done j t ev)))

local notation "serial0" => ByteFace.serial u fit h done p
local notation "quiet0" => ByteFace.dormant u fit h done p

/-- A live native payload read supplies a live put. The extension adds
the same-address edge from the completion-only initializer to that put. -/
theorem failsAtPayload (H : Checks p → (model0).source.g.E)
    (Y : Execution (Carrier model0 p) Nat) (openCut : ¬ v.Finished k)
    (d c s : D) (r : Reader) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx)
    (live : Live model0 p k (.inl (op0 d c s (.take r true i b))))
    (access : (((Consumer.plan b0 d).chan c)).needed r s i b true) :
    ¬ Past (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (Live model0 p k) := by
  let addr := Walk.offset c (((Consumer.plan b0 d).chan c)).capacity s i.val + b.val
  let x := op0 d c s (.take r true i b)
  let w := op0 d c s (.put i b)
  let a := op0 d c s (.old addr)
  obtain ⟨_,_,_,cuts,_,_,_⟩ := W2.Rise.usable u fit h done
  have rd : (model0).source.g.p.access x = .read :=
    (IngressLabel.takeReads u fit h done d c s r true i b).mpr access
  have source : (model0).source.g.x.readsFrom x = w :=
    (IngressLabel.takeLabel u fit h done d c s r true i b).2.2.2
  have putLive : Live model0 p k (.inl w) := by
    change W2.Full.prefixAt model0 k w
    rw [← source]
    exact (exactRestriction (model0).source.g.ok).mp (cuts.family.check k) x live rd
  have wa : ((added model0 p (Join.guarded u h.cold p n) H)).access (.inl a) = .write :=
    IngressLabel.kind u fit h done d c s (.old addr)
  have ww : ((added model0 p (Join.guarded u h.cold p n) H)).access (.inl w) = .write :=
    (IngressLabel.putLabel u fit h done d c s i b).1
  have loc : ((added model0 p (Join.guarded u h.cold p n) H)).address (.inl a) = ((added model0 p (Join.guarded u h.cold p n) H)).address (.inl w) :=
    (IngressLabel.sameAddress u fit h done d c s (.old addr) (.put i b)).mpr rfl
  have lt : serial0 (.inl a) < serial0 (.inl w) := by
    change ByteIndex.nativeNumber u fit h done a < ByteIndex.nativeNumber u fit h done w
    rw [show ByteIndex.nativeNumber u fit h done a = 0 from
      IngressLabel.number u fit h done d c s (.old addr),
      show ByteIndex.nativeNumber u fit h done w = i.val + 1 from
        (IngressLabel.putLabel u fit h done d c s i b).2.2.1]
    exact Nat.zero_lt_succ _
  have edge : ByteTighten.Local (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (.inl a) (.inl w) :=
    ⟨IngressLabel.unexposed u fit h done d c s (.old addr),
      IngressLabel.unexposed u fit h done d c s (.put i b),loc,
      by simp [wa],by simp [ww],.inl lt⟩
  intro past
  exact openCut ((oldLiveIff u fit h done p k d c s addr).mp
    (past _ _ (ByteTighten.added edge) putLive))

#assert_proof_axioms repackSourceNotInitial
#assert_proof_axioms repackTakeNotInitial
#assert_proof_axioms sourceNotInitial
#assert_proof_axioms keepsHit
#assert_proof_axioms sparseClosed
#assert_proof_axioms interiorClosed
#assert_proof_axioms keepsMarked
#assert_proof_axioms oldLiveIff
#assert_proof_axioms failsAtPayload

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressPast
