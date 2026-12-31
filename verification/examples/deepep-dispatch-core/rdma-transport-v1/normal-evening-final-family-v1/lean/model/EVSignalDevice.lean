import EVSignals

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}

open Reference (Parts)
open W2PO W2PO.Sparse

section
variable {plan : D → CommVerify.DeepEP.Normal.Safe.Plan}
    {t : Parts plan} (norm : Parts.Normalized t)
local notation "sp" => sparse norm

/-- Here the local components already account for their internal sync.
The comparison relation has no assumed reads-from function. -/
theorem internalOrder {R : (sp).graph.E → (sp).graph.E → Prop}
    (trans : ∀ i j k, R i j → R j k → R i k)
    (build : Producers norm R) : Explains (sp).graph R := by
  have point : ∀ i j, (W2PO.Sparse.raw t).x.cause i j → R i j := by
    rintro _ _ (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both k a b edge => exact build.1 k a b edge
  have send0 : ∀ i j, (sp).edge i j → R i j := by
    rintro _ _ ⟨d,r,j,byte,f,rfl,rfl⟩
    exact build.2 d r j byte f
  exact fun _ _ => Hull.least R point send0 trans

theorem withHosts {d d' : D} {m : Direct.Map v d n (sp).graph.E (sp).graph.A}
    (first : DHost.Inventory (sp).graph.p (sp).graph.x m)
    {next : Direct.Map v d' n (DHost.Append.graph (sp).graph first).E
      (DHost.Append.graph (sp).graph first).A}
    (second : DHost.Inventory (DHost.Append.graph (sp).graph first).p
      (DHost.Append.graph (sp).graph first).x next)
    {R : (DHost.Append.graph (DHost.Append.graph (sp).graph first) second).E →
      (DHost.Append.graph (DHost.Append.graph (sp).graph first) second).E → Prop}
    (base : Generated (DHost.Append.graph (DHost.Append.graph (sp).graph first) second).p R)
    (build : Producers norm (fun a b => R (.keep (.keep a)) (.keep (.keep b)))) :
    Explains (DHost.Append.graph (DHost.Append.graph (sp).graph first) second) R := by
  exact hostForced second base (hostForced first (restrictHost second base)
    (internalOrder norm (fun _ _ _ => base.trans _ _ _) build))
end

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

/-- The overlay adds PO but does not change memory accesses or scope. -/
theorem coreGenerated {R : (model0).source.g.E → (model0).source.g.E → Prop}
    (base : Generated (model0).source.g.p R) :
    Generated (shell0).p (fun a b => R ⟨false,a⟩ ⟨false,b⟩) :=
  restrictDevice shell0 (cells0).g
    ⟨fun _ _ e => base.direct _ _ (.inl e),
      fun _ _ key => base.once _ _ key,base.trans⟩

theorem sufficient {R : (model0).source.g.E → (model0).source.g.E → Prop}
    (base : Generated (model0).source.g.p R)
    (complete : ∀ e f, Extra u fit h done e f → R e f) :
    Explains (model0).source.g R := by
  have local0 := (localIff u fit h done R).mpr
    (fun d c r a b lt => complete _ _ (.inl ⟨d,c,r,a,b,lt,rfl,rfl⟩))
  have rails := (W2.Full.exactEdges fit h done cells0 R).mp
    (fun i j edge => complete _ _ (.inr edge))
  exact (originIff u fit h done R base.direct base.trans).mpr
    ⟨withHosts norm0 first0 last0 (coreGenerated u fit h done base)
      (sparseViaRails u fit h done base.direct base.trans local0 rails),rails⟩

#assert_proof_axioms internalOrder
#assert_proof_axioms withHosts
#assert_proof_axioms coreGenerated
#assert_proof_axioms sufficient
#print axioms sufficient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
