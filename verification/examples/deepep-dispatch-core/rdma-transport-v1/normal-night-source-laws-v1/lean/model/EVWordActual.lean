import EVWordPlateau
import EVPulse
import EAActual

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
open Q1.Progress.Evening (Backed Current monotone)
set_option maxRecDepth 32768
set_option maxHeartbeats 1400000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {r w : Node}

/-- State value before the reading attempt. This is not necessarily
the sampled number. A non-load argument is unused. -/
def preValue (v : Pair.Trace B) : Node → Nat
  | .get c q i _ => q.value ((v.channel c).cut i)
  | .put c q i => q.value ((v.channel c).cut i)

def NowAt (v : Pair.Trace B) (n k : Nat) :=
  ∀ r, Reads v n r → clock r ≤ k → number v r = preValue v r

theorem nowOfCurrent (all : Current v n) (k : Nat) : NowAt v n k := by
  intro r rd _
  cases r with
  | put => exact False.elim rd
  | get c q i l =>
    change (v.channel c).values i q l = _
    rw [all c i rd.1]
    rfl

/-- No strict change is possible at the post-cut of a load of this
word. Causal visibility at that cut implies a strictly earlier birth. -/
theorem beforeRequest (wr : Writes v n w) (rd : Reads v n r)
    (same : key w = key r) (le : clock w ≤ clock r) :
    clock w < clock r ∧ number v w ≤ preValue v r := by
  cases r with
  | put => exact False.elim rd
  | get c q i l =>
    cases w with
    | get => exact False.elim wr
    | put c' q' j =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      have lt : j < i+1 := Nat.lt_of_le_of_ne le (by
        intro eq
        change j = i+1 at eq
        subst j
        exact (Nat.ne_of_lt (wr.2 i (Nat.lt_succ_self _))) (readPlateau rd.2).symm)
      exact ⟨lt,monotone _ _ (Nat.le_of_lt_succ lt)⟩

theorem delayed_iff (history : Backed v n) (rd : Reads v n r) :
    number v r ≠ preValue v r ↔
      ∃ w, Writes v n w ∧ key w = key r ∧ clock (source v r) < clock w ∧ clock w < clock r := by
  cases r with
  | put => exact False.elim rd
  | get c q i l =>
    obtain ⟨j,start⟩ := (history c i rd.1 q l rd.2).birth
    rw [source_iff.mpr start]
    constructor
    · intro diff
      obtain ⟨t,low,high,inc⟩ := start.stale.mp diff
      exact ⟨.put c q (t+1),signal_iff.mpr ⟨Nat.lt_trans high rd.1,inc⟩,
        rfl,Nat.lt_succ_of_le low,Nat.succ_lt_succ high⟩
    rintro ⟨w,wr,loc,lower,upper⟩
    cases w with
    | get => exact False.elim wr
    | put d x t =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj loc
      have lt := Nat.lt_of_le_of_lt (Nat.le_of_eq start.value.symm) (wr.2 j lower)
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (monotone _ _ (Nat.le_of_lt_succ upper)))

theorem now_iff (history : Backed v n) (rd : Reads v n r) :
    number v r = preValue v r ↔
      ∀ w, Writes v n w → key w = key r → clock w ≤ clock r → clock w ≤ clock (source v r) := by
  constructor
  · intro fresh w wr loc le
    exact Nat.le_of_not_gt fun later => (delayed_iff history rd).mpr
      ⟨w,wr,loc,later,(beforeRequest wr rd loc le).1⟩ fresh
  intro latest
  apply Classical.byContradiction
  intro no
  obtain ⟨w,wr,loc,later,seen⟩ := (delayed_iff history rd).mp no
  exact Nat.not_le_of_lt later (latest w wr loc (Nat.le_of_lt seen))

#assert_proof_axioms nowOfCurrent
#assert_proof_axioms beforeRequest
#assert_proof_axioms delayed_iff
#assert_proof_axioms now_iff
#print axioms now_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
