import NWFrame

/-! Compare the B component through both host appends, then use
the two injections into the tagged product. No event restriction. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.Retag
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO.Sparse
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (y : Original.Programs b) (size : Consumer.Rings b)
    (norm : Original.Standard b y) (clk : Original.Calls b y) (cut : Cut v n)
local notation "s0" => W2PO.Sparse.initial b y size norm clk
local notation "d0" => Original.projected b y size norm clk
local notation "s1" => DeviceView.add cut s0 0
local notation "d1" => DeviceView.add cut d0 0
local notation "s2" => DeviceView.both cut s0
local notation "d2" => DeviceView.both cut d0
local notation "g0" => W2PO.Sparse.shell b y size norm clk cut
local notation "g1" => Ordered.shell b y size norm clk cut

theorem baseMaps (d : D) :
    Stack.output s0 d = Stack.output d0 d := by
  unfold Stack.output Capture.map
  congr 1

theorem firstMaps (d : D) : Stack.output s1 d = Stack.output d1 d :=
  (DeviceView.remap cut s0 0 d).trans
    ((congrArg DHost.Append.mapping (baseMaps b y size norm clk d)).trans
      (DeviceView.remap cut d0 0 d).symm)

theorem lastMaps (d : D) : Stack.output s2 d = Stack.output d2 d :=
  (DeviceView.remap cut s1 1 d).trans
    ((congrArg DHost.Append.mapping (firstMaps b y size norm clk cut d)).trans
      (DeviceView.remap cut d1 1 d).symm)

theorem cores : Thin (g0).p (g1).p (g0).x (g1).x :=
  ((assembled (Original.normalized b y norm)).append
    (baseMaps b y size norm clk 0)).append (firstMaps b y size norm clk cut 1)

variable (a : Graph)
noncomputable abbrev liftE := event a (g0).ok (g1).ok
noncomputable abbrev liftA := addr a (g0).ok (g1).ok
local notation "fwd" => liftE b y size norm clk cut a

theorem rawPair : Static (Collate.graph g0 a) (Collate.graph g1 a) fwd
    (liftA b y size norm clk cut a) := pair a (g0).ok (g1).ok (cores b y size norm clk cut)

theorem liftWriter (d : D) (x : Direct.Row v d n) (f : F) :
    (fwd) ((Stack.output ((top g0).inserted a s2) d).writer x (.output f)) =
      (Stack.output ((Ordered.gap b y size norm clk cut).inserted a d2) d).writer x (.output f) := by
  rw [Boundary.output,Boundary.output,lastMaps b y size norm clk cut d]
  rfl

#assert_proof_axioms baseMaps
#assert_proof_axioms firstMaps
#assert_proof_axioms lastMaps
#assert_proof_axioms cores
#assert_proof_axioms rawPair
#assert_proof_axioms liftWriter
#print axioms rawPair
end Q1.Progress.Output.Dispatch.Late.Night.Retag
