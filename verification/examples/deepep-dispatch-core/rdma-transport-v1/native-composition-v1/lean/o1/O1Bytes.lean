import O1Cells

/-! Use the existing 1584-byte packer and the receiver's normal-width
compute. Padding is arbitrary. The only data supplied to an RDMA cell
is its unpacked source word. Copies use the actual external read values. -/
namespace Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal
open CommVerify.EventGraph
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}

structure Bytes (B : Launch) (d : D) where
  src : Chain.Source
  lo : R → Nat
  experts : R → Nat
  pad : S → Nat → Chain.Row
  legal : ∀ s t, t < B.length s → Nvl.Pack.Legal false (src s t)
  matchesMask : ∀ s t, t < B.length s → Nvl.Pack.mask (src s t) = (B.mask s d t).val

def Bytes.input (a : Bytes B d) := Chain.sender a.src a.lo a.experts

def Bytes.wire (a : Bytes B d) (x : Row v d n) :=
  let k := x.item.key B
  Chain.unpack (Chain.packed k.1 (a.src k.1 k.2) (a.pad k.1 k.2))

def Bytes.value (a : Bytes B d) (x : Row v d n) :=
  Q.spec (a.input x.r) (x.item.key B).1 (x.item.key B).2

theorem Bytes.compute (a : Bytes B d) (x : Row v d n) :
    Q.compute (a.input x.r) (fun u => a.wire x u.field) (fun w => a.wire x (.x w)) =
      a.value x := by
  have h := a.legal _ _ x.actual.eligible.1
  funext f
  cases f with
  | x w => exact Chain.Packed.hidden _ _ _ w
  | domain => exact Chain.Packed.domain _ _ _
  | mask => exact Chain.Packed.masked _ _ _ h
  | idx k =>
    simp only [Q.compute,Use.field,wire,Chain.Packed.idx,
      Nvl.Pack.cast _ (h.2.2 rfl k.val k.isLt).1]
    rfl
  | weight k =>
    simp only [Q.compute,Use.field,wire,Chain.Packed.idx,Chain.Packed.weight _ _ _ h,
      Nvl.Pack.cast _ (h.2.2 rfl k.val k.isLt).1]
    rfl

variable {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A} {a : Bytes B d}

structure Operations (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) (a : Bytes B d) : Prop where
  pack : ∀ x f, P.writeValue (m.writer x (.rdma f)) = a.wire x f
  copy : ∀ x u, P.writeValue (m.writer x (.slot u)) = X.readValue (m.read x (.rdma u.field))
  fill : ∀ x w, P.writeValue (m.writer x (.tile w)) = X.readValue (m.read x (.slot (.x w)))
  emit : ∀ x f, P.writeValue (m.writer x (.output f)) = Q.compute (a.input x.r)
    (fun u => X.readValue (m.read x (.slot u))) (fun w => X.readValue (m.read x (.tile w))) f

structure Observed (X : Execution E Nat) (m : Map v d n E A) (a : Bytes B d)
    (x : Row v d n) : Prop where
  source : ∀ t, X.readsFrom (m.read x t) = m.writer x t
  rdma : ∀ f, X.readValue (m.read x (.rdma f)) = a.wire x f
  slot : ∀ u, X.readValue (m.read x (.slot u)) = a.wire x u.field
  tile : ∀ w, X.readValue (m.read x (.tile w)) = a.wire x (.x w)
  output : ∀ f, X.readValue (m.read x (.output f)) = a.value x f

theorem observe (ok : Consistent P X) (binding : Layout P m) (order : Ordered X m)
    (program : Operations P X m a) (x : Row v d n) : Observed X m a x := by
  have rf := current ok binding order x
  have read (t) : X.readValue (m.read x t) = P.writeValue (m.writer x t) := by
    rw [ok.valueAgreement ((binding t).reader x),rf]
  have packet (f) := (read (.rdma f)).trans (program.pack x f)
  have slot (u) := (read (.slot u)).trans ((program.copy x u).trans (packet u.field))
  have tile (w) := (read (.tile w)).trans ((program.fill x w).trans (slot (.x w)))
  refine ⟨rf,packet,slot,tile,fun f => ?_⟩
  rw [read,program.emit,funext slot,funext tile]
  exact congrFun (a.compute x) f

variable {x : Row v d n}

theorem Observed.metadata (h : Observed X m a x) (lane : CommVerify.DeepEP.Normal.Lane) :
    X.readValue (m.read x (.slot (.domain lane))) = x.item.source.val ∧
    X.readValue (m.read x (.slot (.mask lane))) = (B.mask x.item.source d (x.item.key B).2).val ∧
    (X.readValue (m.read x (.slot (.mask lane)))).testBit x.r.val = true := by
  have legal := a.legal _ _ x.actual.eligible.1
  have mask := (h.slot (.mask lane)).trans ((Chain.Packed.masked _ _ _ legal).trans
    (a.matchesMask _ _ x.actual.eligible.1))
  exact ⟨(h.slot (.domain lane)).trans (Chain.Packed.domain _ _ _),mask,
    by rw [mask]; exact x.actual.eligible.2⟩

#assert_proof_axioms Bytes.compute
#assert_proof_axioms observe
#assert_proof_axioms Observed.metadata
#print axioms observe
end Q1.Progress.Output.Direct
