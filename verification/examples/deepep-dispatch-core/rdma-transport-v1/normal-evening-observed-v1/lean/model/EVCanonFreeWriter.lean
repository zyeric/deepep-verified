import EVFreeWriter

/-! In the fixed Rise model a private-buffer address belongs to the tagged
reference component. Its write label can be recovered from the actual event. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (p : Posting v)

local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0

theorem canonicalWorkWriterCovered (x : Visit v d n) (f : F) (w : (model0).source.g.E)
    (typed : (model0).source.g.p.access w = .write)
    (addr : (model0).source.g.p.address w =
      (model0).source.g.p.address ((model0).source.write d x.row f)) :
    ∃ j, Channel.Image p (model0).source j w := by
  change (Collate.graph shell0 (cells0).g).E at w
  change (Collate.graph shell0 (cells0).g).p.access w = .write at typed
  change (Collate.graph shell0 (cells0).g).p.address w =
    (Collate.graph shell0 (cells0).g).p.address (Collate.cells shell0 (cells0).g ((cells0).write d x.row f)) at addr
  rcases w with ⟨k,e⟩
  have side : k = true := congrArg (fun a : (Collate.graph shell0 (cells0).g).A => a.1) addr
  subst k
  have wr : EveningC.Reference.access e = .write := typed
  change (⟨true, EveningC.Reference.addr e⟩ : (Collate.graph shell0 (cells0).g).A) =
    ⟨true, (EveningC.Reference.gear v d n).place x.row f⟩ at addr
  have loc := eq_of_heq (Sigma.mk.inj addr).2
  obtain ⟨y,_,eq⟩ := EveningC.Reference.fillWriters x.row f e wr loc
  obtain ⟨time,path⟩ := Output.line h.cold y.actual
  let a : Channel.Port v n := ⟨d,⟨y,time,path⟩,.work f⟩
  have same : (⟨true,e⟩ : (Collate.graph shell0 (cells0).g).E) = a.write (model0).source :=
    congrArg (Collate.cells shell0 (cells0).g) eq
  refine ⟨a.wr p,?_⟩
  rw [same]
  exact .wr a

/-- Full same-address write coverage for every mapped writer on the fixed
Rise graph. The regularity premise is required only for the data case. -/
theorem canonicalWriterCovered {i : Event p} {e : (model0).source.g.E}
    (hit : Channel.Image p (model0).source i e)
    (typed : (model0).source.g.p.access e = .write) (w : (model0).source.g.E)
    (write : (model0).source.g.p.access w = .write)
    (addr : (model0).source.g.p.address w = (model0).source.g.p.address e)
    (regular : ¬ (model0).source.g.p.initializes w) :
    ∃ j, Channel.Image p (model0).source j w := by
  cases hit with
  | rd a =>
    have invalid := (a.physical (model0).source).1.read.symm.trans typed
    contradiction
  | wr a =>
    obtain ⟨d,x,t|f⟩ := a
    · exact dataWriterCovered (model0) p x t w write addr regular
    · exact canonicalWorkWriterCovered u fit h done p x f w write addr

#assert_proof_axioms canonicalWorkWriterCovered
#assert_proof_axioms canonicalWriterCovered
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
