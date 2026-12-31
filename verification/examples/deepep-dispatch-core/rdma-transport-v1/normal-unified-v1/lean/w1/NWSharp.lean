import NWUnified
import NWNegative

/-! On the very two graphs returned at first success, transporting the
least masks gives correct outputs and consistent restrictions of the
layered graph. Nevertheless those masks are not its causal prefixes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.DeepEP.Normal (F)
open Entrance Retag
open Q1.Progress.Evening (Provider)
open _root_.W2.Mask (Past Family)
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000

section
variable {B : Launch} {v : Pair.Trace B} {u : DLayout.SharedInput B} {m : Nat}
  {fit : ∀ d, Output.Evening.Fits B d} {h : Provider v m}
  {fin : v.Finished m} (z x : Supplied u fit h fin)

theorem tier (fit : ∀ d, Output.Evening.Fits B d) (h : Provider v m)
    (fin : v.Finished m) (a : Source v m u) : W2.Tier (layered fit h fin a).source := by
  let b := channels u h fin fit
  let size := rings u h fin fit
  let cut := atCut h.cold fin
  let front := Original.withReaders b (run b) size (standard b) (calls b) cut
  let p := Ordered.gap b (run b) size (standard b) (calls b) cut
  have pre := Ordered.before b (run b) size (standard b) (calls b) cut a
  have late := (W2PO.before_iff_late p front a.g a.m).mp pre
  intro d r t f
  exact (W2PO.to_emit p front a.g r f (a.write d t f)).mpr (late d r f)

def emitted (live : z.source.g.E → Prop) (d : D) (r : R) (s : S)
    (t j : Nat) (f : F) (value : Nat) :=
  let b := (channels u h fin fit d).plan
  let cap := ((z.placed.view (rings u h fin fit)).port d).capture
  let P := _root_.W2.Mask.program z.source.g.p live
  ∃ i : b.Event r, b.key i = (s,t) ∧ b.row i = j ∧
    P.access (cap.ev i.1 r (.emit i.2 f)) = .write ∧
    P.writeValue (cap.ev i.1 r (.emit i.2 f)) = value

theorem tableAt {f : z.source.g.E → x.source.g.E} {l : z.source.g.A → x.source.g.A}
    (names : Identified fit h fin z x f) (same : Static z.source.g x.source.g f l)
    {left : z.source.g.E → Prop} {right : x.source.g.E → Prop}
    (agree : ∀ i, left i ↔ right (f i)) : emitted z left = emitted x right := by
  funext d r s t j g value
  apply propext
  apply exists_congr
  intro i
  let e := ((z.placed.view (rings u h fin fit)).port d).capture.ev i.1 r (.emit i.2 g)
  let q := ((x.placed.view (rings u h fin fit)).port d).capture.ev i.1 r (.emit i.2 g)
  have which : f e = q := names.2.1 d i.1 r (.emit i.2 g)
  have typ := (same.access e).trans (congrArg x.source.g.p.access which)
  have val := (same.stores e).trans (congrArg x.source.g.p.writeValue which)
  have on := agree e
  rw [which] at on
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · rw [_root_.W2.Mask.wr,_root_.W2.Mask.wr]
    exact and_congr on (iff_of_eq (congrArg (fun a => a = .write) typ))
  exact iff_of_eq (congrArg (fun a => a = value) val)

def StrictGap :=
  (¬ ∃ masks, Family x.source.g.p x.source.g.x (W2.Full.Combined x) masks) ∧
  ∃ masks : Nat → x.source.g.E → Prop,
    (∀ k, ValidAt x.source.g (masks k) ∧ emitted x (masks k) = Visible z k) ∧
    (∀ i t, W2.Full.Combined x i t → ∀ k, masks k i ↔ t < k) ∧
    (∀ k n, k ≤ n → ∀ i, masks k i → masks n i) ∧
    ¬ ∀ k, Past x.source.g.x (masks k)
theorem gapAt (transfer : Transport z x) (good : W2.Full.AllCuts z)
    (bad : ¬ W2.FitsTime x.source) : StrictGap z x := by
  have no (masks) (cal : Family x.source.g.p x.source.g.x (W2.Full.Combined x) masks) : False := by
    apply bad
    refine ⟨masks,?_,cal.grows,cal.past,cal.check⟩
    intro i t hit
    apply cal.exactAt
    cases hit with
    | fill y l f => exact .inr ⟨_,y,_,l,.fill f,rfl,rfl⟩
    | emit y l f => exact .inl (W2PO.Sparse.Window.allRows x _ y l f).2
  obtain ⟨f,l,r,left,right,names,same,marks,_,_,valid,_⟩ := transfer
  let masks := fun k i => W2.Full.prefixAt z k (r i)
  have when0 : ∀ i t, W2.Full.Combined x i t → ∀ k, masks k i ↔ t < k := by
    intro i t hit k
    have marked := (marks (r i) t).mpr (by rw [right]; exact hit)
    exact good.family.exactAt _ _ marked k
  have grows : ∀ k n, k ≤ n → ∀ i, masks k i → masks n i :=
    fun k n le i => good.family.grows k n le (r i)
  refine ⟨fun ⟨_,cal⟩ => no _ cal,masks,?_,when0,grows,
    fun past => no masks ⟨when0,grows,past,valid⟩⟩
  intro k
  refine ⟨valid k,?_⟩
  exact (tableAt z x names same (left := W2.Full.prefixAt z k) (right := masks k)
    (fun i => by unfold masks; rw [left])).symm
end

theorem sharp :
    ∃ m, ∃ h : Provider Wrap.v m, ∃ first : First Wrap.v m,
      let a := W2.Full.Canon.cells Wrap.input h.cold m
      let z := W2.Rise.model Wrap.input Wrap.fits h first.1
      let x := layered Wrap.fits h first.1 a
      Online.packed Wrap.v m = (m,.accepted) ∧ Endpoint z ∧
      ModelAt Wrap.input Wrap.fits h first.1 a x ∧ Relates Wrap.fits h first.1 z x ∧
      MinimalWrap x ∧ ¬ CarriesEdges x z ∧ StrictGap z x := by
  obtain ⟨_,init,fair,legal⟩ := wrapInput
  obtain ⟨m,h,first,main,old,rel,map⟩ := (unified Wrap.input Wrap.fits init).fair.mp ⟨fair,legal⟩
  let a := W2.Full.Canon.cells Wrap.input h.cold m
  let z := W2.Rise.model Wrap.input Wrap.fits h first.1
  let x := layered Wrap.fits h first.1 a
  obtain ⟨inv,bad⟩ := W2.temporal x (Wrap.confirm x) (tier Wrap.fits h first.1 a)
  have small := shrink x inv
  exact ⟨m,h,first,(main.schedule m).1.mpr (Nat.le_refl _),main,old,rel,small,
    noTransport x z small main.fitsTime,gapAt z x map main.data.timing bad⟩

#assert_proof_axioms tier
#assert_proof_axioms tableAt
#assert_proof_axioms gapAt
#assert_proof_axioms sharp
#print axioms sharp
end Q1.Progress.Output.Dispatch.Late.Night
