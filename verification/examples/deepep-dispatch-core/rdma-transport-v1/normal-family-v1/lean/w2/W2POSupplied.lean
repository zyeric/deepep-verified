import W2POProgram

/-! Glue a thinned order through the existing supplied graph API. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Device
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family)
set_option maxRecDepth 32768
set_option maxHeartbeats 980000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    {g : Graph} (b : Boundary g)
    (base : InPlace (channels u h done fit) g)
    (o : Observers (base.view (rings u h done fit)))
    (a : Source v n u) (r : Trim (b.order a.g))
    (support : Need (b.inserted a.g (base.view (rings u h done fit)))
      (Collate.maps g a.g a.m) r.x.cause)
    (sep : ∀ d, Live.Unique (base.view (rings u h done fit)) d)

noncomputable def supplied : Supplied u fit h done :=
  Overlay.input (u := u) (v := v) (n := n) (g := r.graph) (m := Collate.maps g a.g a.m) fit h done
    (placement b r base (rings u h done fit)) (observe b r (z := base.view (rings u h done fit)) o)
    (need b r (z := base.view (rings u h done fit)) (m := a.m) support)
    (w := fun d => Boundary.gear a.g (a.w d) g)
    (fun d => r.provider (P := (Collate.graph g a.g).p) (d := d) (a := u.bytes d)
      (w := Boundary.gear a.g (a.w d) g) (m := Collate.maps g a.g a.m d)
      r.valid rfl (b.provider a.g (d := d) (m := a.m d) (w := a.w d) (a.provider d)))
    (fun d => keepUnique b r (z := base.view (rings u h done fit)) (d := d) (sep d))
    (fun d => keepApart b r (base.view (rings u h done fit)) (d := d) (a.m d))

theorem retained :
    let q := supplied (fit := fit) (h := h) (done := done) b base o a r support sep
    let z := base.view (rings u h done fit)
    q.Checked ∧ q.source.g.x = r.x ∧
    q.source.g.p = proposed (b.inserted a.g z) (Collate.maps g a.g a.m) ∧
    (∀ d, q.placed.run d = base.run d ∧
      q.observers.host d = (b.observing a.g o).host d ∧
      q.source.w d = Boundary.gear a.g (a.w d) g) ∧
    (∀ mark seen, Family q.source.g.p q.source.g.x mark seen ↔
      Family (Collate.graph g a.g).p (Collate.graph g a.g).x mark seen ∧
      (∀ k i j, r.edge i j → seen k j → seen k i)) := by
  let q := supplied (fit := fit) (h := h) (done := done) b base o a r support sep
  let size := rings u h done fit
  let y := placement b r base size
  let s := Overlay.schedule (g := r.graph) (z := (base.view size).move (embed b r))
    (m := Collate.maps g a.g a.m) (need b r (z := base.view size) (m := a.m) support)
  refine ⟨q.checked,rfl,sameProgram b r (base.view size) a.m,?_,family b r s⟩
  intro d
  refine ⟨?_,rfl,rfl⟩
  apply Reattach.ext
  intro c
  have one := ((s.device y).exactRun size d c).1
  have two := (base.exactRun size d c).1
  have mid := (y.view size).same s.inclusion d
  have orig := (base.view size).same (embed b r) d
  exact eq_of_heq (one.trans ((heq_of_eq (congrArg (fun x => x.run c) (mid.trans orig))).trans
    two.symm))

#assert_proof_axioms supplied
#assert_proof_axioms retained
#print axioms retained
end Q1.Progress.Output.Dispatch.W2PO.Device
