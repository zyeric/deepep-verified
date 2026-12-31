import DOutput
import DLayoutRows

/-! End-to-end value and source identities in the original graph.
Read an RDMA byte, a queue word, a staged word or an output field for
the *same* selected cell. The underlying address spaces have different
units. They are not collapsed to one uniform-sized address. -/
namespace Q1.Progress.Output.Dispatch.Capture
open CommVerify.DeepEP.Normal
open Chain (Reader ByteIx)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
variable {p : Safe.Plan} {g : Graph} {r : Reader} (z : Capture g p)

def origin (p : Safe.Plan) {r : Reader} (j : p.Event r) :=
  (p.chan j.1).selectedAt r j.2

def index (p : Safe.Plan) {r : Reader} (j : p.Event r) : (p.chan j.1).T (origin p j).1 :=
  ⟨(origin p j).2,(((p.valid j.1).route r).position j.2).1⟩

def landed (j : p.Event r) (b : ByteIx) :=
  (z.network j.1).put (origin p j).1 (index p j) b

def ingress (j : p.Event r) (b : ByteIx) :=
  (z.network j.1).take (origin p j).1 r true (index p j) b

theorem bytes (j : p.Event r) (b : ByteIx) :
    g.x.readsFrom (z.ingress j b) = z.landed j b ∧
      g.x.readValue (z.ingress j b) = (p.packed j.1).value (origin p j).1 (origin p j).2 b :=
  (z.network j.1).bytes (p.valid j.1) _ _ _ _ _ (((p.valid j.1).route r).position j.2).2.1

theorem load (j : p.Event r) (u : Use) :
    g.x.readsFrom (z.ev j.1 r (.load j.2 u)) = z.ev j.1 r (.put j.2 u.field) ∧
    g.x.readValue (z.ev j.1 r (.load j.2 u)) = Q.wire (p.input r) (p.q j.1 r) j.2 u.field := by
  have src := (z.safe.output j.1 r j.2).2.1 u
  have ok := (((z.execution.run j.1).flow.reduce (p.valid j.1) r _ _).mp ((z.execution.run j.1).ready r)).ok
  have val := ok.valueAgreement (r := .load j.2 u) rfl
  rw [src] at val
  exact ⟨(z.device j.1 r).place.fromLocal (r := .load j.2 u) rfl src,val⟩

theorem tile (j : p.Event r) (w : XWord) :
    g.x.readsFrom (z.ev j.1 r (.pull j.2 w)) = z.ev j.1 r (.fill j.2 w) ∧
    g.x.readValue (z.ev j.1 r (.pull j.2 w)) = Q.wire (p.input r) (p.q j.1 r) j.2 (.x w) := by
  have src := (z.safe.output j.1 r j.2).2.2.1 w
  have ok := (((z.execution.run j.1).flow.reduce (p.valid j.1) r _ _).mp ((z.execution.run j.1).ready r)).ok
  have val := ok.valueAgreement (r := .pull j.2 w) rfl
  rw [src] at val
  exact ⟨(z.device j.1 r).place.fromLocal (r := .pull j.2 w) rfl src,
    val.trans (((z.protocol j.1 r).staged j.2 w).trans (z.load j (.x w)).2)⟩

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {ch : D → Chain.Channel} {a : Direct.Bytes B d} {h : DLayout.Channels B d ch}

/-- Global observations in fixed coordinate units. -/
structure Data (y : Capture g (DLayout.plan a h)) (x : Direct.Row v d n)
    (j : (DLayout.plan a h).Event x.r) : Prop where
  field : Bridge.Fields B d x.item (DLayout.plan a h) x.r y.execution j
  rdma : ∀ b, g.x.readsFrom (y.ingress j b) = y.landed j b ∧
    g.x.readValue (y.ingress j b) = Chain.packed x.item.source
      (a.src x.item.source (x.item.key B).2) (a.pad x.item.source (x.item.key B).2) b
  queue : ∀ u, g.x.readsFrom (y.ev j.1 x.r (.load j.2 u)) = y.ev j.1 x.r (.put j.2 u.field) ∧
    g.x.readValue (y.ev j.1 x.r (.load j.2 u)) = a.wire x u.field
  staged : ∀ w, g.x.readsFrom (y.ev j.1 x.r (.pull j.2 w)) = y.ev j.1 x.r (.fill j.2 w) ∧
    g.x.readValue (y.ev j.1 x.r (.pull j.2 w)) = a.wire x (.x w)
  output : ∀ f, g.x.readsFrom (y.ev j.1 x.r (.fetch j.2 f)) = y.ev j.1 x.r (.emit j.2 f) ∧
    g.x.readValue (y.ev j.1 x.r (.fetch j.2 f)) = a.value x f

theorem data (y : Capture g (DLayout.plan a h)) (x : Direct.Row v d n)
    {j : (DLayout.plan a h).Event x.r} (m : Bridge.Matches B d x.item (DLayout.plan a h) x.r j) :
    Data y x j := by
  have words := DLayout.queueWire a h x m
  have bytesAt := DLayout.selectedPacked a h x.actual m
  have fields := Bridge.fieldsOf y.execution m
  exact ⟨fields,fun b => ⟨(y.bytes j b).1,(y.bytes j b).2.trans (congrFun bytesAt b)⟩,
    fun u => ⟨(y.load j u).1,(y.load j u).2.trans (congrFun words _)⟩,
    fun w => ⟨(y.tile j w).1,(y.tile j w).2.trans (congrFun words _)⟩,
    fun f => ⟨(y.fetch j f).1,(fields.fetch f).2⟩⟩

#assert_proof_axioms bytes
#assert_proof_axioms load
#assert_proof_axioms tile
#assert_proof_axioms data
#print axioms data
end Q1.Progress.Output.Dispatch.Capture
