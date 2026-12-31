import NWLogPrefix

/-! One unbounded program on live polling events. Program order uses the
transitive closure of successive positive writes of a word. The initial
write does not gain a program-order edge. Only the orders of the supplied
execution are masked. There is no choice of RF or value here. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Program Consistent)
open Pulse (Node Reads Writes clock key number live)

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {n : Nat} {a b : Node}

def Observed (v : Pair.Trace B) (a : Node) := Reads v (clock a) a
def Active (v : Pair.Trace B) (a : Node) := Written v a ∨ Observed v a

noncomputable def allIssues (v : Pair.Trace B) : Program Node (D × Word) Nat where
  access a := (issuer v (clock a)).access a
  address := key
  writeValue := number v
  programOrder a b := Written v a ∧ Written v b ∧ key a = key b ∧
    0 < clock a ∧ clock a < clock b
  release := Written v
  acquire := Observed v
  scopeCompatible a b := key a = key b
  initializes a := clock a = 0

def visible (v : Pair.Trace B) (X : Execution Node Nat) :=
  _root_.W2.Mask.execution X (Active v)

theorem allRead : (allIssues v).access a = .read ↔ Observed v a := Pulse.rd
theorem allWrite : (allIssues v).access a = .write ↔ Written v a := Pulse.wr

theorem liveActive (seen : live v n n a) : Active v a :=
  seen.2.imp (fun w => (writeAt.mp w).2) (fun r => (readAt.mp r).2)

theorem activeLive (act : Active v a) (le : clock a ≤ n) : live v n n a :=
  ⟨le,act.imp (fun w => writeAt.mpr ⟨le,w⟩) (fun r => readAt.mpr ⟨le,r⟩)⟩

#assert_proof_axioms allRead
#assert_proof_axioms allWrite
#assert_proof_axioms liveActive
#assert_proof_axioms activeLive
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
