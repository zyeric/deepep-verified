import AMClosure

/-! Once the same-address constraints have been generated, the PO may
also go against the old serial clock. The feasibility condition is the
absence of a directed cycle. No well order, finite bound or linear
extension of the resulting PO is required. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program execution)
set_option maxHeartbeats 4000000

variable {E A : Type} {s t : EveningC.SerialCut.Schedule E A} {R : E → E → Prop}
    {X : Execution E Nat} {x y : E}

def Acyclic (R : E → E → Prop) := ∀ a, ¬ Chain R a a

theorem chain_free (ok : Consistent (ordered (program s) R) X) : Acyclic R :=
  fun i path => ok.causeIrrefl i (path.causal ok)

theorem tight (h : _root_.W2.Open.Intervals s)
    (cover : Covers (program s) (Chain R)) (safe : Acyclic R) :
    Consistent (ordered (program s) R) (least s R) :=
  extend h (fun _ _ e => .edge e) cover (fun a b => .join a b) safe

theorem exists_iff (h : _root_.W2.Open.Intervals s)
    (cover : Covers (program s) (Chain R)) :
    (∃ Y, Consistent (ordered (program s) R) Y) ↔ Acyclic R :=
  ⟨fun ⟨_,ok⟩ => chain_free ok, fun safe => ⟨_,tight h cover safe⟩⟩

theorem invertFree (h : _root_.W2.Open.Intervals s)
    (cover : Covers (program s) (Chain R)) (safe : Acyclic R)
    (ne : x ≠ y) (miss : ¬ Chain R x y) :
    Consistent (ordered (program s) R) (recause (execution s) (insert R y x)) ∧
      insert R y x y x := by
  refine ⟨extend h (fun _ _ e => .inl (.edge e)) (fun a b e => .inl (cover a b e))
    insert_trans ?_,.inr ⟨.inl rfl,.inl rfl⟩⟩
  rintro a (loop | ⟨l,r⟩)
  · exact safe _ loop
  rcases l with rfl|u <;> rcases r with rfl|v
  · exact ne rfl
  · exact miss v
  · exact miss u
  exact miss (.join v u)

/-- Here t is an observation calendar. Only s needs serial intervals. -/
theorem allNoBack_iff (h : _root_.W2.Open.Intervals s)
    (cover : Covers (program s) (Chain R)) (safe : Acyclic R) :
    (∀ Y, Consistent (ordered (program s) R) Y → NoBack t Y) ↔ Across t R := by
  constructor
  · intro all i j a b lt
    apply Classical.byContradiction
    intro miss
    have ne : i ≠ j := by rintro rfl; exact Nat.lt_irrefl _ lt
    obtain ⟨ok,rev⟩ := invertFree h cover safe ne miss
    exact Nat.not_le_of_lt lt (all _ ok j i b a rev)
  intro span Y ok i j a b cause
  exact Nat.le_of_not_lt fun lt =>
    ok.causeIrrefl i (ok.causeTrans cause ((span j i b a lt).causal ok))

#assert_proof_axioms chain_free
#assert_proof_axioms tight
#assert_proof_axioms exists_iff
#assert_proof_axioms invertFree
#assert_proof_axioms allNoBack_iff
#print axioms allNoBack_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
