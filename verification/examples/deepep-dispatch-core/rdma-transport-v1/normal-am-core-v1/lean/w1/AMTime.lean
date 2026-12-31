import AMChoice
import W2Bank

/-! Control cuts only see floor(t/2). For the same actual execution,
RF decides consistency of every restriction, cause decides Past.
A retiming cannot avoid these two tests while preserving all marks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution Program)
open _root_.W2.Stream (byCut active date)
open _root_.W2.Mask (Family Past)
open EveningC.SerialCut (Schedule program)
set_option maxHeartbeats 2400000
variable {E A : Type} {s : Schedule E A} {X : Execution E Nat}
    {P : Program E A Nat} {i j : E}
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def stamp (s : Schedule E A) (i : E) := (s.time i).1 / 2

def NoBack (s : Schedule E A) (X : Execution E Nat) :=
  ∀ i j, active s i → active s j → X.cause i j → stamp s i ≤ stamp s j

def Timely (s : Schedule E A) (X : Execution E Nat) :=
  ∀ r, s.access r = .read → stamp s (X.readsFrom r) ≤ stamp s r

theorem inside {k : Nat} (on0 : active s i) : byCut s k i ↔ stamp s i < k := by
  unfold byCut stamp
  exact ⟨fun h => by have := h.2; omega,fun h => ⟨on0,by omega⟩⟩

theorem past_iff :
    (∀ k, Past (maskX X (active s)) (byCut s k)) ↔ NoBack s X := by
  constructor
  · intro closed i j a b step
    exact Nat.le_of_lt_succ ((inside a).mp
      (closed (stamp s j + 1) i j ⟨a,b,step⟩ ((inside b).mpr (Nat.lt_succ_self _))))
  rintro local0 k i j ⟨a,b,step⟩ early
  exact (inside a).mpr (Nat.lt_of_le_of_lt (local0 i j a b step) ((inside b).mp early))

theorem activeOk (ok : Consistent P X) (same : P.access = s.access) :
    Consistent (maskP P (active s)) (maskX X (active s)) := by
  apply (_root_.W2.Mask.exactRestriction ok).mpr
  intro r _ h
  unfold active
  rw [← same,ok.rfIsWrite h]
  decide

theorem valid_iff (ok : Consistent P X) (same : P.access = s.access) :
    (∀ k, Consistent (maskP P (byCut s k)) (maskX X (byCut s k))) ↔ Timely s X := by
  have wr (r) (rd : P.access r = .read) : active s (X.readsFrom r) := by
    unfold active
    rw [← same,ok.rfIsWrite rd]
    decide
  constructor
  · intro good r rd
    have a : active s r := by unfold active; rw [rd]; decide
    rw [← same] at rd
    have h := (_root_.W2.Mask.exactRestriction ok).mp (good (stamp s r + 1))
      r ((inside a).mpr (Nat.lt_succ_self _)) rd
    exact Nat.le_of_lt_succ ((inside (wr r rd)).mp h)
  intro t k
  apply (_root_.W2.Mask.exactRestriction ok).mpr
  intro r early rd
  exact (inside (wr r rd)).mpr (Nat.lt_of_le_of_lt
    (t r (by rw [← same]; exact rd)) ((inside early.1).mp early))

theorem calendar (ok : Consistent P X) (same : P.access = s.access) :
    Family (maskP P (active s)) (maskX X (active s)) (date s) (byCut s) ↔
    Timely s X ∧ NoBack s X := by
  have eq k := _root_.W2.Mask.nested P X (s := byCut s k) (t := active s) (fun _ a => a.1)
  rw [← valid_iff ok same,← past_iff]
  constructor
  · intro family
    refine ⟨fun k => ?_,family.past⟩
    have a := family.check k
    rw [(eq k).1,(eq k).2] at a
    exact a
  rintro ⟨all,past⟩
  refine ⟨?_,?_,past,?_⟩
  · rintro i t ⟨a,rfl⟩ k
    exact inside a
  · intro m n le i h
    exact (inside h.1).mpr (Nat.lt_of_lt_of_le ((inside h.1).mp h) le)
  intro k
  rw [(eq k).1,(eq k).2]
  exact all k

theorem anyCalendar (ok : Consistent P X) (same : P.access = s.access) :
    (∃ masks, Family (maskP P (active s)) (maskX X (active s)) (date s) masks) ↔
      Timely s X ∧ NoBack s X := by
  constructor
  · intro cert
    have order := (_root_.W2.Mask.criterion (activeOk ok same)).mp cert
    constructor
    · intro r rd
      have typ : P.access r = .read := by rw [same]; exact rd
      have a : active s r := by unfold active; rw [rd]; decide
      have b : active s (X.readsFrom r) := by
        unfold active
        rw [← same,ok.rfIsWrite typ]
        decide
      exact order _ _ _ _ ⟨b,rfl⟩ ⟨a,rfl⟩ (.source (_root_.W2.Mask.rd.mpr ⟨a,typ⟩) (.refl r))
    intro i j a b edge
    exact order i j _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ (.cause ⟨a,b,edge⟩ (.refl j))
  exact fun pair => ⟨_,(calendar ok same).mpr pair⟩

theorem timelyAll (ok : Consistent P X) (same : P.access = s.access) :
    (∀ Y, FixedOrders X Y → Consistent P Y → Timely s Y) ↔
      ∀ i, s.access i = .read → ∀ z, Candidate P X i z → stamp s z ≤ stamp s i := by
  constructor
  · intro all i rd
    have typ : P.access i = .read := by rw [same]; exact rd
    exact (uniform_iff ok typ (fun z _ => stamp s z ≤ stamp s i)).mp
      (fun Y eq good => all Y eq good i rd)
  intro guard Y eq good i rd
  exact guard i rd _ ((candidate good (by rw [same]; exact rd)).change eq)

#assert_proof_axioms inside
#assert_proof_axioms past_iff
#assert_proof_axioms activeOk
#assert_proof_axioms valid_iff
#assert_proof_axioms calendar
#assert_proof_axioms anyCalendar
#assert_proof_axioms timelyAll
#print axioms anyCalendar
end Q1.Progress.Output.Dispatch.Late.Night.AM
