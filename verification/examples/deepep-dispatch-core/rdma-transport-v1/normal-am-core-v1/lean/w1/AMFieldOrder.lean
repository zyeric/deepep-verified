import AMDepEquivalent
import ECFieldsDirect

/-! Source-level dependency selection for the logical stream.
Keep all real copies, posts and tile fills. A scalar emit uses only
its slot inputs, while an X emit uses only its own tile stage. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.DeepEP.Normal (Use F XWord)
open EveningC.SerialCut (program prior)
open _root_.W2.Stream (Event Posting Issue Ended load fill pull deposit take store stage emit)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B}

inductive Edge (p : Posting v) : Event p → Event p → Prop
  | input (i : Issue v) (f : F) : Edge p (load p i f) (fill p i f)
  | post (x : p.Written) (f : F) : Edge p (pull p x.val f) (deposit p x f)
  | save (e : Ended v) (w : XWord) : Edge p (take p e (.x w)) (store p e w)
  | arg (e : Ended v) (w : XWord) : Edge p (stage p e w) (emit p e (.x w))
  | scalar (e : Ended v) (t : Use) (f : F) (hit : EveningC.Fields.slotInput f t) :
      Edge p (take p e t) (emit p e f)

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) {i j : Event p} {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def steps (i j : Event p) := basis (program sch) i j ∨ Edge p i j

theorem nonX {t : Use} {f : F} (hit : EveningC.Fields.slotInput f t) : Deps.NonX t := by
  intro w eq
  subst t
  cases f <;> simp [EveningC.Fields.slotInput] at hit

theorem parent (d : Edge p i j) : Depends p i j := by
  cases d with
  | input a f => exact .input a f
  | post x f => exact .post x f
  | save e w => exact .save e w
  | arg e w => exact .arg e w (.x w)
  | scalar e t f _ => exact .operand e t f

theorem required (edge : steps u cold p i j) : Deps.essential u cold p i j := by
  rcases edge with loc | d
  · exact Deps.basic u cold p loc
  cases d with
  | input a f => exact Deps.essential_input u cold p a f
  | post x f => exact Deps.essential_post u cold p x f
  | save e w => exact Deps.essential_save u cold p e w
  | arg e w => exact Deps.essential_arg u cold p e w (.x w)
  | scalar e t f hit => exact Deps.essential_operand u cold p e t f (nonX hit)

theorem inLinks : ∀ i j, steps u cold p i j → links u cold p i j :=
  fun _ _ h => (required u cold p h).1

theorem inFlow : ∀ i j, steps u cold p i j → flow u cold p i j :=
  fun i j h => Deps.included u cold p i j (required u cold p h)

theorem chronological : ∀ i j, steps u cold p i j → prior sch i j :=
  Deps.chronological u cold p (inFlow u cold p)

theorem generates_iff (sub : ∀ a b, R a b → flow u cold p a b) :
    (∀ a b, steps u cold p a b → Chain R a b) ↔
    ∀ a b, steps u cold p a b → R a b := by
  constructor
  · exact fun gen _ _ h => Deps.essential_direct u cold p (required u cold p h) R sub (gen _ _ h)
  exact fun keep _ _ h => .edge (keep _ _ h)

theorem basisKept : ∀ i j, basis (program sch) i j → steps u cold p i j :=
  fun _ _ h => .inl h

theorem coverage : Covers (program sch) (Chain (steps u cold p)) :=
  basis_generates (Clocked.serial sch) (trace_ranked u.bytes cold p) (basisKept u cold p)

#assert_proof_axioms nonX
#assert_proof_axioms parent
#assert_proof_axioms required
#assert_proof_axioms inLinks
#assert_proof_axioms inFlow
#assert_proof_axioms chronological
#assert_proof_axioms generates_iff
#assert_proof_axioms basisKept
#assert_proof_axioms coverage
#print axioms generates_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
