import W2PlusEvery
import W2PlusClient
import W2Wrap

/-! Retain the original Wrap.single witness. In addition explicitly
instantiate one C reference on that trace for both comparison products.
There is no identity assumption on the hidden C carrier in Wrap.single. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO.Sparse (product missing missingFlow)
open W2PO.Sparse.Window (Coherent assemble)
set_option maxRecDepth 49152
set_option maxHeartbeats 8700000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} (u : DLayout.SharedInput B)
  (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
  (done : v.Finished n)

noncomputable def fixedGraph : Supplied u fit h done :=
  product fit h done (Canon.cells u h.cold n)

theorem all :
    let z := fixedGraph u fit h done
    Complete z ∧ FitsTime z.source ∧ Coherent z ∧ AllCuts z ∧
    z.Checked ∧ z.Indexed ∧ z.Public ∧ Late.OutputAt z := by
  intro z
  have good := preserves fit h done (Canon.cells u h.cold n) (Canon.guard u h.cold n)
  have both := implies z good
  exact ⟨good,both.1,assemble z both.2,universal z good,z.checked,z.byKey,z.exported,Late.output z⟩

theorem customer :
    ∃ n, ∃ cut : Cut Wrap.v n, Fixed Wrap.v n ∧
    ∃ h : Q1.Progress.Evening.Provider Wrap.v n,
    ∃ old : Source Wrap.v n Wrap.input, Wrap.Witness h cut.done old ∧
    ∃ orig : Supplied Wrap.input Wrap.fits h cut.done,
      SameGraph Wrap.input Wrap.fits h cut.done old orig ∧ Wrap.Confirmed orig ∧
    let a := Canon.cells Wrap.input h.cold n
    let z := fixedGraph Wrap.input Wrap.fits h cut.done
    Wrap.Witness h cut.done a ∧
    (∃ q : Supplied Wrap.input Wrap.fits h cut.done,
      SameGraph Wrap.input Wrap.fits h cut.done a q ∧ Wrap.Confirmed q ∧
      Tier q.source ∧ Inversion q ∧ ¬ FitsTime q.source ∧ q.Agree z) ∧
    orig.Agree z ∧ Wrap.Confirmed z ∧ z.Checked ∧ z.Indexed ∧ z.Public ∧ Late.OutputAt z ∧
    Complete z ∧ FitsTime z.source ∧ Coherent z ∧ AllCuts z ∧
    ¬ Ordered.Bracket (z.placed.view (rings Wrap.input h cut.done Wrap.fits))
      z.source.write z.source.read ∧
    ¬ Ordered.XFlow (z.placed.view (rings Wrap.input h cut.done Wrap.fits))
      z.observers z.source.m z.source.write z.source.read := by
  obtain ⟨n,cut,fixed,_,h,old,w,orig,same,conf,_⟩ := Wrap.single
  obtain ⟨e,_,col⟩ := Wrap.witness cut 1 0 1
  let x : Direct.Row Wrap.v 0 n := ⟨7,e,col.actual⟩
  let a := Canon.cells Wrap.input h.cold n
  let z := fixedGraph Wrap.input Wrap.fits h cut.done
  have used := Wrap.strengthen h cut.done a (Wrap.active h cut.done a)
  obtain ⟨q,other,tier⟩ := W2.witness Wrap.input Wrap.fits h cut.done a
  have no := temporal q (Wrap.confirm q) tier
  obtain ⟨good,fit,co,whole,ok,keys,pub,out⟩ := all Wrap.input Wrap.fits h cut.done
  exact ⟨n,cut,fixed,h,old,w,orig,same,conf,used,
    ⟨q,other,Wrap.confirm q,tier,no.1,no.2,q.agree z⟩,orig.agree z,Wrap.confirm z,
    ok,keys,pub,out,good,fit,co,whole,
    W2PO.Sparse.missing Wrap.fits h cut.done a x,W2PO.Sparse.missingFlow Wrap.fits h cut.done a x⟩

#assert_proof_axioms fixedGraph
#assert_proof_axioms all
#assert_proof_axioms customer
#print axioms customer
end Q1.Progress.Output.Dispatch.W2.Full
