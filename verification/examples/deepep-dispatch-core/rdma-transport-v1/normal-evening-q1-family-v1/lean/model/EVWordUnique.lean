import EVControl

/-! A word version can be recovered from a single returned number.
No analogous assumption about mask or tuple data is made. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
open CommVerify.EventGraph (Program Execution Consistent)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {a b : Node}

theorem numbered (x : Writes v n a) (y : Writes v n b)
    (loc : key a = key b) (num : number v a = number v b) : a = b := by
  cases a with
  | get => exact False.elim x
  | put c w i =>
    cases b with
    | get => exact False.elim y
    | put d u j =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj loc
      have eq : i = j := Nat.le_antisymm
        (Nat.le_of_not_gt (fun lt => (Nat.ne_of_lt (x.2 j lt)) num.symm))
        (Nat.le_of_not_gt (fun lt => (Nat.ne_of_lt (y.2 i lt)) num))
      exact congrArg (Node.put c w) eq

variable {E A : Type} {P : Program E A Nat} {T : Execution E Nat} {w r : E}

/-- A local property at the actual address and actual number. -/
def DistinctAt (P : Program E A Nat) (w : E) :=
  ∀ v, P.access v = .write → P.address v = P.address w →
    P.writeValue v = P.writeValue w → v = w

theorem DistinctAt.restrict {s : E → Prop} (h : DistinctAt P w) :
    DistinctAt (_root_.W2.Mask.program P s) w :=
  fun v write loc val => h v (_root_.W2.Mask.wr.mp write).2 loc val

theorem DistinctAt.matching (h : DistinctAt P w) (ok : Consistent P T)
    (read : P.access r = .read) (loc : P.address w = P.address r) :
    T.readsFrom r = w ↔ T.readValue r = P.writeValue w := by
  refine ⟨fun eq => (ok.valueAgreement read).trans (congrArg P.writeValue eq),?_⟩
  intro val
  exact h _ (ok.rfIsWrite read) ((ok.rfSameAddress read).trans loc.symm)
    ((ok.valueAgreement read).symm.trans val)

theorem uniqueWord (write : Writes v n a) : DistinctAt (code v n) a :=
  fun _ wr0 loc num => numbered (wr.mp wr0) write loc num

/-- The alternative execution need only agree on this particular
active lane. Coherence and the other reads are free to differ. -/
theorem restore (history : Evening.Backed v n) (read : Reads v n a)
    {U : Execution Node Nat} (ok : Consistent (code v n) U) :
    U.readsFrom a = source v a ↔ U.readValue a = number v a := by
  obtain ⟨write,loc,num,_⟩ := backed history read
  exact ((uniqueWord write).matching ok (rd.mpr read) loc).trans
    ⟨fun e => e.trans num.symm,fun e => e.trans num⟩

#assert_proof_axioms numbered
#assert_proof_axioms DistinctAt.restrict
#assert_proof_axioms DistinctAt.matching
#assert_proof_axioms uniqueWord
#assert_proof_axioms restore
#print axioms restore
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
