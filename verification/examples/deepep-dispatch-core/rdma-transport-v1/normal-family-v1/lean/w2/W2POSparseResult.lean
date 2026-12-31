import W2POSparseHost
import DSingle
import DFlow

/-! A genuine Supplied instance requiring neither the all-to-all B
tier nor a cross-component ingress-to-fill edge. It cannot be used for
the separate Bracket client. Both old and new q occur at the same n. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family)
set_option maxRecDepth 32768
set_option maxHeartbeats 6700000

section General
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n) (a : Source v n u)

noncomputable def product : Supplied u fit h done :=
  let b := channels u h done fit
  let size := rings u h done fit
  let cut := atCut h.cold done
  let g := shell b (run b) size (standard b) (calls b) cut
  let y := front b (run b) size (standard b) (calls b) cut
  let z := y.view size
  let o := readers b (run b) size (standard b) (calls b) cut
  let sep := unique b (run b) size (standard b) (calls b) cut
  Device.supplied (top g) y o a (bridge z a) (cover z a) sep

theorem consume :
    let b := channels u h done fit
    let size := rings u h done fit
    let cut := atCut h.cold done
    let g := shell b (run b) size (standard b) (calls b) cut
    let y := front b (run b) size (standard b) (calls b) cut
    let z := y.view size
    let o := readers b (run b) size (standard b) (calls b) cut
    let q := product fit h done a
    q.Checked ∧ q.Indexed ∧ q.Public ∧ q.source.Traceable ∧
    q.source.g.x = (bridge z a).x ∧ q.source.g.p = (Overlay.schedule (before z a)).program ∧
    (∀ d, q.placed.run d = run b d ∧
      q.observers.host d = ((top g).observing a.g o).host d ∧
      q.source.w d = Boundary.gear a.g (a.w d) g) ∧
    (∀ d, ∀ x : Direct.Row v d n, ∀ j : (z.plan d).Event x.r, ∀ byte f,
      ¬ q.source.g.x.cause (((q.placed.view size).port d).capture.ingress j byte)
        (q.source.write d x f)) ∧
    (∀ mark seen, Family q.source.g.p q.source.g.x mark seen ↔
      Family (Collate.graph g a.g).p (Collate.graph g a.g).x mark seen ∧
      (∀ k, Need ((top g).inserted a.g z) (Collate.maps g a.g a.m)
        (fun i j => seen k j → seen k i))) := by
  intro b size cut g y z o q
  have sep := unique b (run b) size (standard b) (calls b) cut
  obtain ⟨ck,ex,po,old,_⟩ := Device.retained (top g) y o a (bridge z a) (cover z a) sep
  refine ⟨ck,q.byKey,q.exported,q.source.traced,ex,po,?_,?_,?_⟩
  · intro d
    exact ⟨(old d).1.trans (eqRun b (run b) size (standard b) (calls b) cut d),(old d).2⟩
  · intro d x j byte f
    exact noReturn z a ((z.port d).capture.ingress j byte) (a.write d x f)
  · intro mark seen
    rw [show q.source.g.p = (Overlay.schedule (before z a)).program from po]
    exact Thin.family ((top g).order a.g) (before z a) mark seen

theorem missing {d} (x : Direct.Row v d n) :
    let q := product fit h done a
    ¬ Ordered.Bracket (q.placed.view (rings u h done fit)) q.source.write q.source.read := by
  intro q span
  let z := q.placed.view (rings u h done fit)
  obtain ⟨j,t,ev,_⟩ := (z.port d).each h.cold done.complete x
  obtain ⟨_,_,_,_,_,_,_,noEdge,_⟩ := consume fit h done a
  exact noEdge d x j 0 .domain (span d x j t ev 0 .domain .domain).1
theorem missingFlow {d} (x : Direct.Row v d n) :
    let q := product fit h done a
    ¬ Ordered.XFlow (q.placed.view (rings u h done fit)) q.observers q.source.m
      q.source.write q.source.read := by
  intro q flow
  obtain ⟨j,_,_,_,chain⟩ := flow d x
  obtain ⟨_,_,_,_,_,_,_,noEdge,_⟩ := consume fit h done a
  exact noEdge d x j 0 (.x 0) (chain 0 0).1
end General

theorem active :
    ∃ n, ∃ cut : Cut Wrap.v n, ∃ h : Q1.Progress.Evening.Provider Wrap.v n,
    ∃ a : Source Wrap.v n Wrap.input, Wrap.Witness h cut.done a ∧
    (∃ q : Supplied Wrap.input Wrap.fits h cut.done,
      Entrance.SameGraph Wrap.input Wrap.fits h cut.done a q ∧ Wrap.Confirmed q ∧
      q.Indexed ∧ q.Public) ∧
    let p := product Wrap.fits h cut.done a
    Wrap.Confirmed p ∧ p.Indexed ∧ p.Public ∧
    ¬ Ordered.Bracket (p.placed.view (rings Wrap.input h cut.done Wrap.fits))
      p.source.write p.source.read ∧
    ¬ Ordered.XFlow (p.placed.view (rings Wrap.input h cut.done Wrap.fits))
      p.observers p.source.m p.source.write p.source.read := by
  obtain ⟨n,cut,_,_,h,a,wit,client⟩ := Wrap.single
  obtain ⟨e,_,col⟩ := Wrap.witness cut 1 0 1
  let x : Direct.Row Wrap.v 0 n := ⟨7,e,col.actual⟩
  let p := product Wrap.fits h cut.done a
  exact ⟨n,cut,h,a,wit,client,Wrap.confirm p,p.byKey,p.exported,missing Wrap.fits h cut.done a x,
    missingFlow Wrap.fits h cut.done a x⟩

#assert_proof_axioms product
#assert_proof_axioms consume
#assert_proof_axioms missing
#assert_proof_axioms missingFlow
#assert_proof_axioms active
#print axioms consume
#print axioms active
end Q1.Progress.Output.Dispatch.W2PO.Sparse
