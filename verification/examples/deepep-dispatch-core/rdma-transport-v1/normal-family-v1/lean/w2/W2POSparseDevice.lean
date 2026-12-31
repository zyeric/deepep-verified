import W2POSparse
import DReattach

/-! Reassemble actual B devices on the smaller cross-component relation.
Only the original queue normalization convention and clock anchoring
are required in addition to the producer's own programs. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Reference (Parts)
open Chain (Reader)
set_option maxRecDepth 32768
set_option maxHeartbeats 3400000

section Local
variable {p : D → Safe.Plan} {t : Parts p} (norm : Parts.Normalized t)

def delivery (d c : D) : Delivery (sparse norm).graph ((p d).chan c) c ((p d).packed c) where
  clock := (t d c).flow.c
  timed := (t d c).flow.timed
  E := (t d c).flow.E
  plane := (t d c).flow.graph
  attached s := {
    image := image norm (.ingress d c s)
    source := fun _ _ => rfl
    value := fun _ _ => rfl
    co := fun _ _ => Union.same (Parts.family t)
    cause := fun i j => internal norm (k := .ingress d c s) (i := i) (j := j) }
  land := (t d c).flow.land
  look := (t d c).flow.look

def receiver (d c : D) (r : Reader) :
    Device (sparse norm).graph ((p d).valid c) (delivery norm d c) r :=
  ⟨(t d c).v r,image norm (.queue d c r)⟩

theorem localRx (d c : D) (r : Reader) :
    (receiver norm d c r).run = (t d c).e r :=
  exactRun norm (.queue d c r) (norm d c r)

theorem machine (d c : D) (r : Reader) : Machine (receiver norm d c r) := by
  have edges := ((t d c).flow.reduce ((p d).valid c) r _ _).mp ((t d c).ready r)
  have eq := localRx norm d c r
  constructor <;> rw [eq]
  · exact edges.seen
  · exact edges.cache
  · exact edges.issued
  · exact edges.first
  · exact edges.step
  · exact edges.last
  · exact edges.reserve
  · exact edges.rx
  · exact edges.deliver
  · exact edges.staged
  · exact edges.result

def capture (d : D) : Capture (sparse norm).graph (p d) :=
  ⟨delivery norm d,receiver norm d,machine norm d⟩

theorem original (d c : D) : (capture norm d).joint c = t d c :=
  DHost.Inclusion.joint_eq rfl rfl (funext (localRx norm d c))

theorem atSelection (d : D) {r} (j : (p d).Event r) (byte : Chain.ByteIx) (f : F) :
    (sparse norm).x.cause ((capture norm d).ingress j byte)
      ((capture norm d).ev j.1 r (.put j.2 f)) :=
  .add ⟨d,r,j,byte,f,rfl,rfl⟩
end Local

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) {t : Parts (Consumer.plan b)}
    (norm : Parts.Normalized t) (clk : Consumer.Anchored b t)

def placed : InPlace b (sparse norm).graph where
  received := capture norm
  anchored := clk
  visible := atSelection norm

theorem preserved (size : Consumer.Rings b) (d c : D) :
    (((placed b norm clk).view size).runs d).run c = t d c := original norm d c

variable (y : Original.Programs b) (usual : Original.Standard b y) (calls : Original.Calls b y)

abbrev real := placed b (Original.normalized b y usual) (Original.anchored b y calls)

theorem sameRuns (size : Consumer.Rings b) (d : D) :
    (real b y usual calls).run d = y d := by
  apply Reattach.ext
  intro c
  have first := ((real b y usual calls).exactRun size d c).1
  have second := preserved b (Original.normalized b y usual) (Original.anchored b y calls) size d c
  have last := (Original.keep (Original.packing b d c) ((y d).run c)).1
  exact eq_of_heq (first.trans ((heq_of_eq second).trans last))

#assert_proof_axioms delivery
#assert_proof_axioms receiver
#assert_proof_axioms localRx
#assert_proof_axioms machine
#assert_proof_axioms capture
#assert_proof_axioms original
#assert_proof_axioms atSelection
#assert_proof_axioms placed
#assert_proof_axioms preserved
#assert_proof_axioms sameRuns
#print axioms original
#print axioms sameRuns
end Q1.Progress.Output.Dispatch.W2PO.Sparse
