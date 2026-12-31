import NWDevice
import NWEvents

/-! Fix the provisioned source before constructing either product.
Transport every event and address by its branch and payload. Exact
program order and same-address causes survive. The layered model can
have additional causes between different locations. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.Retag
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Q1.Progress.Evening (Provider)
open W2PO.Sparse
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (fit : ∀ d, Output.Evening.Fits B d) (h : Provider v n)
    (done : v.Finished n) (a : Source v n u)
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => atCut h.cold done
local notation "g0" => W2PO.Sparse.shell b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "g1" => Ordered.shell b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "gap0" => Ordered.gap b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "base0" => front b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "s0" => InPlace.view base0 size0
local notation "y0" => product fit h done a
local notation "z0" => W2.Rise.connect fit h done a
local notation "fwd" => liftE b0 (run b0) size0 (standard b0) (calls b0) end0 a.g
local notation "loc0" => liftA b0 (run b0) size0 (standard b0) (calls b0) end0 a.g
local notation "raw0" => rawPair b0 (run b0) size0 (standard b0) (calls b0) end0 a.g

/-- Make the witness of Entrance.concrete explicit. -/
noncomputable def layered : Supplied u fit h done :=
  let b := b0
  let size := size0
  let cut := end0
  let y := Ordered.device b (run b) size (standard b) (calls b) cut a.g
  let o := Ordered.host b (run b) size (standard b) (calls b) cut a.g
  let pre := Ordered.before b (run b) size (standard b) (calls b) cut a
  let old := Ordered.original b (run b) size (standard b) (calls b) cut a
  let sep := Ordered.unique b (run b) size (standard b) (calls b) cut a.g
  let v0 := Original.withReaders b (run b) size (standard b) (calls b) cut
  let edge := gap0
  Overlay.input fit h done y o pre old sep (fun d => edge.apart a.g v0 (a.m d))

local notation "x0" => layered fit h done a

theorem materialized : ModelAt u fit h done a x0 := by
  refine modelAt (Entrance.consume u fit h done a) ?_
  let b := b0
  let size := size0
  let cut := end0
  let y := Ordered.device b (run b) size (standard b) (calls b) cut a.g
  let o := Ordered.host b (run b) size (standard b) (calls b) cut a.g
  let pre := Ordered.before b (run b) size (standard b) (calls b) cut a
  have old := Ordered.original b (run b) size (standard b) (calls b) cut a
  have sep := Ordered.unique b (run b) size (standard b) (calls b) cut a.g
  let v0 := Original.withReaders b (run b) size (standard b) (calls b) cut
  let edge := gap0
  have result := Overlay.reassembled fit h done y o pre old sep (fun d => edge.apart a.g v0 (a.m d))
  refine ⟨result.1,(x0).source.traced,HEq.rfl,HEq.rfl,?_⟩
  intro d
  have eq : (x0).placed.run d = y.run d :=
    Reattach.ext _ _ (fun c => eq_of_heq (result.2.2.2 d c))
  exact ⟨eq,eq.trans (Ordered.back b (run b) size (standard b) (calls b) cut a.g d),
    HEq.rfl,HEq.rfl,HEq.rfl⟩

theorem inject {i j : (z0).source.g.E} (same : (fwd) i = (fwd) j) : i = j :=
  (inverse a.g (g0).ok (g1).ok i).symm.trans
    ((congrArg (event a.g (g1).ok (g0).ok) same).trans (inverse a.g (g0).ok (g1).ok j))

theorem program (i j : (z0).source.g.E) :
    (z0).source.g.p.programOrder i j ↔ (x0).source.g.p.programOrder ((fwd) i) ((fwd) j) := by
  obtain ⟨_,_,_,_,_,po,_⟩ := W2PO.Sparse.consume fit h done a
  change (y0).source.g.p.programOrder i j ↔ _
  rw [po]
  have emit := liftWriter b0 (run b0) size0 (standard b0) (calls b0) end0 a.g
  constructor
  · rintro (e|⟨d,x,t,f,used,rfl,rfl⟩)
    · exact .inl (((raw0).po _ _).mp e)
    exact .inr ⟨d,x,t,f,used,rfl,emit d x f⟩
  rintro (e|⟨d,x,t,f,used,ei,ej⟩)
  · exact .inl (((raw0).po _ _).mpr e)
  exact .inr ⟨d,x,t,f,used,inject fit h done a ei,
    inject fit h done a (ej.trans (emit d x f).symm)⟩

theorem small (i j : (z0).source.g.E) (e : (z0).source.g.x.cause i j) :
    (x0).source.g.x.cause ((fwd) i) ((fwd) j) := by
  let rel := fun i j => (x0).source.g.x.cause ((fwd) i) ((fwd) j)
  have trans : ∀ i j k, rel i j → rel j k → rel i k :=
    fun _ _ _ a b => (x0).source.g.ok.causeTrans a b
  have old : ∀ i j, (y0).source.g.x.cause i j → rel i j := by
    intro l r path
    refine W2PO.Hull.least (old := (Collate.graph g0 a.g).x.cause)
      (edge := (bridge s0 a).edge) rel (fun i j e => Or.inl ((raw0).subset i j e)) ?_ trans path
    intro i j mark
    apply (x0).source.g.ok.programOrderCausal
    apply (program fit h done a i j).mp
    obtain ⟨_,_,_,_,_,po,_⟩ := W2PO.Sparse.consume fit h done a
    change (y0).source.g.p.programOrder i j
    rw [po]
    exact Or.inr mark
  refine W2PO.Hull.least (old := (y0).source.g.x.cause)
    (edge := (W2.Full.framed fit h done a).edge) rel old ?_ trans e
  rintro _ _ ⟨d,x,j,_,byte,f,k,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
  · exact Or.inr (by decide : 0 < 1)
  exact Or.inr (by decide : 1 < 2)

theorem retagged : Static (z0).source.g (x0).source.g fwd loc0 := by
  have p := raw0
  refine ⟨p.access,p.location,p.stores,p.initial,p.release,p.acquire,p.scope,
    program fit h done a,p.source,p.load,p.coherence,small fit h done a,?_⟩
  intro i j eq edge
  have loc := (p.location i).symm.trans ((congrArg (loc0) eq).trans (p.location j))
  exact W2PO.Hull.keep (W2PO.Hull.keep (p.localBack i j eq
    ((((gap0).order a.g).localCause loc).mp edge)))

/-- The branch correspondence also preserves the interpretation of
every named operation, receiver event, ingress byte and host event. -/
def Identified (z x : Supplied u fit h done) (f : z.source.g.E → x.source.g.E) :=
  (∀ d, ∀ r : Direct.Row v d n, ∀ op : W2.Full.Op,
    f (op.event z.source r) = op.event x.source r) ∧
  (∀ d c r e, f ((z.placed.received d).ev c r e) = (x.placed.received d).ev c r e) ∧
  (∀ d r, ∀ j : (Consumer.plan b0 d).Event r, ∀ byte,
    f ((z.placed.received d).ingress j byte) = (x.placed.received d).ingress j byte) ∧
  (∀ d r k b, f (z.observers.host d r k b) = x.observers.host d r k b) ∧
  (∀ d, ∀ r : Direct.Row v d n, ∀ t : Direct.Stage,
    f ((z.source.m d).read r t) = (x.source.m d).read r t ∧
    f ((z.source.m d).writer r t) = (x.source.m d).writer r t)

theorem identified : Identified fit h done z0 x0 fwd := by
  have host : ∀ d r k b, (fwd) ((z0).observers.host d r k b) = (x0).observers.host d r k b := by
    intro d r k b
    rcases two d with rfl|rfl <;> rfl
  refine ⟨?_,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,host,?_⟩
  · intro d r op
    cases op <;> rfl
  intro d x t
  cases t with
  | output f =>
    have wr := W2.Full.writerEq fit h done a d x f
    have emit := liftWriter b0 (run b0) size0 (standard b0) (calls b0) end0 a.g d x f
    exact ⟨host d x.r (x.item.row B d x.r) f,(congrArg (fwd) wr).trans emit⟩
  | _ => exact ⟨rfl,rfl⟩

structure Relates (z x : Supplied u fit h done) : Prop where
  same : Correspond z x
  events : ∃ f : z.source.g.E → x.source.g.E, ∃ l : z.source.g.A → x.source.g.A,
    (∃ r : x.source.g.E → z.source.g.E, (∀ i, r (f i) = i) ∧ (∀ i, f (r i) = i)) ∧
    (∃ s : x.source.g.A → z.source.g.A, (∀ i, s (l i) = i) ∧ (∀ i, l (s i) = i)) ∧
    Static z.source.g x.source.g f l ∧ Identified fit h done z x f

theorem relates : Relates fit h done z0 x0 := by
  exact ⟨correspond _ _,fwd,loc0,
    ⟨event a.g (g1).ok (g0).ok,inverse a.g (g0).ok (g1).ok,inverse a.g (g1).ok (g0).ok⟩,
    ⟨addr a.g (g1).ok (g0).ok,addrInverse a.g (g0).ok (g1).ok,addrInverse a.g (g1).ok (g0).ok⟩,
    retagged fit h done a,identified fit h done a⟩

theorem canonical :
    let c := W2.Full.Canon.cells u h.cold n
    let z := W2.Rise.model u fit h done
    let x := layered fit h done c
    ModelAt u fit h done c x ∧ Relates fit h done z x :=
  ⟨materialized fit h done _,relates fit h done _⟩

#assert_proof_axioms layered
#assert_proof_axioms materialized
#assert_proof_axioms inject
#assert_proof_axioms program
#assert_proof_axioms small
#assert_proof_axioms retagged
#assert_proof_axioms identified
#assert_proof_axioms relates
#assert_proof_axioms canonical
#print axioms canonical
end Q1.Progress.Output.Dispatch.Late.Night.Retag
