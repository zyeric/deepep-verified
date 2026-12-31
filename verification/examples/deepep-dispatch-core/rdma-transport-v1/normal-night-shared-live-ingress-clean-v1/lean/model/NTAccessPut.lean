import NTNative
import EVIngressUnique

/-! The least original physical prefix can retain a native put before
completion only through a retained read of that put. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open CommVerify.DeepEP.Normal.Chain.Channel (Mem)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open _root_.W2.Mask (rd wr backward exactRestriction)
open Reference (Parts)
open Entrance Channel FieldOrder Join

set_option maxRecDepth 65536
set_option maxHeartbeats 240000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "z0" => W2.Rise.model u fit h done
local notation "old0" => W2.Full.fixedGraph u fit h done
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "norm0" => Original.normalized b0 (Entrance.run b0) (standard b0)
local notation "raw0" => W2PO.Sparse.raw parts0
local notation "sparse0" => W2PO.Sparse.sparse norm0
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "init0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "front0" => W2PO.Sparse.front b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "view0" => InPlace.view front0 size0
local notation "lift0" => SourceNative.putBack u fit h done
local notation "op0" => IngressLabel.event u fit h done

variable {p : Posting v}
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

private noncomputable def rawPut (d c s : D)
    (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx) : (raw0).E :=
  ⟨.ingress d c s,ByteIndex.memEvent u fit h done d c s (.put i b)⟩

private theorem hitNotPut (d c s : D)
    (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx)
    (a : D) (r : Reader) (j : (Consumer.plan b0 a).Event r) (t : ByteIx) :
    (Parts.capture norm0 a).ingress j t ≠ rawPut u fit h done d c s i b := by
  intro eq
  have put : (raw0).p.access (rawPut u fit h done d c s i b) = .write :=
    (IngressLabel.putLabel u fit h done d c s i b).1
  have forbidden := W2PO.Sparse.Window.byteAllowed norm0
    (W2PO.Sparse.Window.parts b0) a j.1 r j.2 t
  exact forbidden d c s ((congrArg (raw0).p.access eq).trans put) (congrArg Sigma.fst eq)

private theorem sparsePutNoCause (d c s : D)
    (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx)
    {a f : (raw0).E} (edge : (sparse0).x.cause a f) :
    a ≠ rawPut u fit h done d c s i b := by
  refine W2PO.Hull.least (fun e _ => e ≠ rawPut u fit h done d c s i b)
    ?_ ?_ (fun _ _ _ previous _ => previous) edge
  · intro a f prior same
    subst a
    exact W2PO.Sparse.quiet (fun d' c' =>
      (W2PO.Sparse.Window.parts b0 d' c').toNative)
      (ByteIndex.memEvent u fit h done d c s (.put i b)) f prior
  · rintro _ _ ⟨d',r,j,t,_,rfl,rfl⟩
    exact hitNotPut u fit h done d c s i b d' r j t

/-- At an unfinished cut the byte-store is retained exactly when some
    actual physical read in that very cut names it. Completion retains
    all physical nodes, including stores with no earlier demand. -/
theorem putWhen {H : Checks p → (z0).source.g.E} {Y : Execution (Carrier z0 p) Nat}
    (g : Join.Recorded z0 p H Y) (k : Nat) (d c s : D)
    (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx) :
    let w : Carrier z0 p := .inl (op0 d c s (.put i b))
    (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access w = .write ↔
      v.Finished k ∨ ∃ a : (z0).source.g.E,
        (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl a) = .read ∧ (maskX Y (Live z0 p k)).readsFrom (.inl a) = w := by
  intro w
  constructor
  · intro write
    by_cases finished : v.Finished k
    · exact .inl finished
    right
    refine Classical.byContradiction ?_
    intro missing
    obtain ⟨_,_,_,_,same,_,_⟩ := W2.Rise.usable u fit h done
    let target := rawPut u fit h done d c s i b
    have livePut : W2.Full.prefixAt old0 k (lift0 target) := by
      have live := (wr.mp write).1
      change W2.Full.prefixAt z0 k (lift0 target) at live
      rwa [same] at live
    obtain ⟨label,t,path,marked,lt⟩ := livePut.resolve_left finished
    let cal := (W2.Full.all u fit h done).2.2.2.1
    let keptRaw : (raw0).E → Prop := fun e =>
      e ≠ target ∧ W2.Full.prefixAt old0 k (lift0 e)
    have closedRaw : W2.Full.ClosedSet (sparse0).graph keptRaw := by
      constructor
      · intro a e edge keep
        exact ⟨sparsePutNoCause u fit h done d c s i b edge,
          cal.family.past k (lift0 a) (lift0 e) (W2PO.Hull.keep (.inr (.both (show (shell0).x.cause (.keep (.keep a)) (.keep (.keep e)) from edge)))) keep.2⟩
      · intro e keep read
        refine ⟨?_,(exactRestriction (old0).source.g.ok).mp (cal.family.check k)
          (lift0 e) keep.2 read⟩
        intro eq
        apply missing
        refine ⟨lift0 e,rd.mpr ⟨?_,read⟩,?_⟩
        · change W2.Full.prefixAt z0 k (lift0 e)
          rw [same]
          exact keep.2
        exact (g.actual.physicalData (lift0 e)).1.trans
          (congrArg (fun a : (raw0).E => (Sum.inl (lift0 a) : Carrier z0 p)) eq)
    let kept : (old0).source.g.E → Prop :=
      W2PO.Sparse.Split.cells (g := shell0) (cells0).g
        (W2PO.Sparse.Split.pop (g := DeviceView.nextGraph end0 init0 0)
          (W2PO.Sparse.Split.pop (g := (sparse0).graph) keptRaw))
    let bridge0 := W2PO.Sparse.bridge view0 cells0
    let schedule := Overlay.schedule (g := bridge0.graph)
      (z := (view0).move (W2PO.Device.embed (W2PO.Sparse.top shell0) bridge0))
      (m := Collate.maps shell0 (cells0).g (cells0).m)
      (W2PO.Device.need (W2PO.Sparse.top shell0) bridge0 (z := view0) (m := (cells0).m)
        (W2PO.Sparse.cover view0 cells0))
    obtain ⟨past,back⟩ : W2.Full.ClosedSet (old0).source.g kept :=
      W2.Full.liftC view0 cells0 schedule
        (W2.Full.liftOne (DeviceView.inventory end0 (DeviceView.add end0 init0 0) 1)
          (W2.Full.liftOne (DeviceView.inventory end0 init0 0) closedRaw))
    have keepMark (e : (old0).source.g.E) (t : Nat)
        (m : W2.Full.Combined old0 e t) (earlier : t < k) : kept e := by
      have seen := (cal.family.exactAt _ _ m k).mpr earlier
      rcases m with ⟨⟨d',c',r,row,face⟩,rfl,rfl⟩|⟨_,_,_,_,op,rfl,rfl⟩
      · cases face with
        | hit byte => exact ⟨hitNotPut u fit h done d c s i b d' r ⟨c',row.index⟩ byte,seen⟩
        | emit f =>
          refine ⟨?_,seen⟩
          intro eq
          have tag := congrArg Sigma.fst eq
          cases tag
      cases op <;> exact True.intro
    have keepTarget : kept (lift0 target) :=
      backward back past path (keepMark label t marked lt)
    exact keepTarget.1 rfl
  · rintro (finished|⟨a,read,source⟩)
    · exact (putWrite u fit h done (p:=p) (H:=H) k d c s i b).mpr
        (show W2.Full.prefixAt z0 k (op0 d c s (.put i b)) from .inl finished)
    exact source ▸ (g.actual.restriction k).rfIsWrite read

/-- Outside completion, the only backing demands for this put are live
    payload takes of the same ticket and byte. Another reader's skip
    does not remove a shared ticket's write. -/
theorem putWhenPayload {H : Checks p → (z0).source.g.E} {Y : Execution (Carrier z0 p) Nat}
    (g : Join.Recorded z0 p H Y) (k : Nat) (d c s : D)
    (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx) :
    (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl (op0 d c s (.put i b))) = .write ↔
      v.Finished k ∨ ∃ r : Reader,
        (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl (op0 d c s (.take r true i b))) = .read := by
  refine Iff.trans (putWhen u fit h done g k d c s i b) ?_
  by_cases finished : v.Finished k
  · simp [finished]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨e,read,rf⟩
    have native : (z0).source.g.p.access e = .read := (rd.mp read).2
    have origin : (z0).source.g.x.readsFrom e = op0 d c s (.put i b) :=
      Sum.inl.inj ((g.actual.physicalData e).1.symm.trans rf)
    have address : (z0).source.g.p.address (op0 d c s (.put i b)) = (z0).source.g.p.address e :=
      origin ▸ (z0).source.g.ok.rfSameAddress native
    have quiet : ¬ Definite.Exposed u fit h done e :=
      fun higher => IngressLabel.unexposed u fit h done d c s (.put i b)
        ((Definite.exposedAddress u fit h done _ _ address).mpr higher)
    obtain ⟨d',c',s',m,rfl⟩ := (IngressLabel.unexposedIff u fit h done e).mp quiet
    cases m with
    | old a =>
      have bad := (IngressLabel.kind u fit h done d' c' s' (.old a)).symm.trans native
      cases bad
    | put j t =>
      have bad := (IngressLabel.putLabel u fit h done d' c' s' j t).1.symm.trans native
      cases bad
    | take r data j t =>
      have same := IngressLabel.uniqueOperation u fit h done
        ⟨d',c',s',.put j t⟩ ⟨d,c,s,.put i b⟩
        ((IngressLabel.takeLabel u fit h done d' c' s' r data j t).2.2.2.symm.trans origin)
      obtain ⟨dd,rest⟩ := Sigma.mk.inj same
      subst d'
      obtain ⟨cc,rest⟩ := Sigma.mk.inj (eq_of_heq rest)
      subst c'
      obtain ⟨ss,rest⟩ := Sigma.mk.inj (eq_of_heq rest)
      subst s'
      obtain ⟨rfl,rfl⟩ := Mem.put.inj (eq_of_heq rest)
      cases data with
      | true => exact ⟨r,read⟩
      | false =>
        exact False.elim (finished ((nativeMeta u fit h done (p:=p) (H:=H) k d c s r j t).mp read).1)
  · rintro ⟨r,read⟩
    exact ⟨_,read,(backsTake u fit h done g k d c s r true i b read).2.2.1⟩

#assert_proof_axioms hitNotPut
#assert_proof_axioms sparsePutNoCause
#assert_proof_axioms putWhen
#assert_proof_axioms putWhenPayload

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess
