import AMGateStart

/-! The same execution works for all successful clock families.
Its definition has no clock argument.  The equalities here include
the unmapped inspections and all fields of the execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting Issue Event)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {C : (Issue v → Nat) → Prop}
local notation "model0" => W2.Rise.model u fit h done

noncomputable def exactDevice (z : Supplied u fit h done) (p : Posting v) : Execution (Event p) Nat :=
  greatest z p (fun _ => False)

theorem reflectAll (fixed0 : OnGraph z) (p : Posting v) :
    Realizes z p z.source.g.x.cause (exactDevice z p) := (unrestricted fixed0 p).2

theorem greatest_eq (fixed0 : OnGraph z) (agrees : CompleteAgreement z p C) :
    greatest z p C = exactDevice z p := by
  have eq : Aug z p C = Aug z p (fun _ => False) := by
    funext i j
    apply propext
    constructor
    · exact fun edge => Or.imp_right (fun a => ⟨a.1,fun _ no => False.elim no⟩) edge
    exact fun edge => Or.imp_right (fun a => ⟨a.1,forcedStamp fixed0 agrees a.1⟩) edge
  unfold exactDevice greatest
  rw [eq]

theorem fixedWitness_iff (fixed0 : OnGraph z) :
    Joint z p C (exactDevice z p) ↔ CompleteAgreement z p C := by
  refine ⟨fun q => ⟨_,q,reflectAll fixed0 p⟩,fun agree => ?_⟩
  rw [← greatest_eq fixed0 agree]
  exact greatestJoint fixed0 ((fullDevice_iff fixed0).mp agree).1

theorem chooseFirst (main : Endpoint model0) (p : Posting v) :
    let z := model0
    let X := exactDevice z p
    Realizes z p z.source.g.x.cause X ∧ Cell X = Visible z ∧ Returns z X ∧
      (∀ t k, Carries z p X t k) ∧
      ∀ C : (Issue v → Nat) → Prop,
        Joint z p C X ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t := by
  intro z X
  have fixed0 := onGraph main
  have base := (unrestricted fixed0 p).1
  exact ⟨reflectAll fixed0 p,base.running.table,base.running.terminal,
    fun t => (carries_iff t fixed0).mpr base.forward,
    fun _ => (fixedWitness_iff fixed0).trans (gateExact main)⟩

#assert_proof_axioms reflectAll
#assert_proof_axioms greatest_eq
#assert_proof_axioms fixedWitness_iff
#assert_proof_axioms chooseFirst
#print axioms chooseFirst
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
