import NWNarrow
import NWWiden

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Pulse (Node clock)

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}

theorem allCutsIffRetained :
    (∀ n, Consistent (issuer v n) (part v X n)) ↔
    Consistent (allIssues v) (visible v X) ∧
      ∀ r, Observed v r → clock (X.readsFrom r) ≤ clock r := by
  constructor
  · intro cuts
    have ok : Consistent (allIssues v) (visible v X) :=
      ofCofinal (fun n => ⟨n,Nat.le_refl _,cuts n⟩)
    exact ⟨ok,fun r rd => (consistentIffRetained ok).mp (cuts (clock r)) r rd⟩
  · rintro ⟨ok,retain⟩ n
    exact (consistentIffRetained ok).mpr fun r rd =>
      Nat.le_trans (retain r (readAt.mp rd).2) (readAt.mp rd).1

#assert_proof_axioms allCutsIffRetained
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
