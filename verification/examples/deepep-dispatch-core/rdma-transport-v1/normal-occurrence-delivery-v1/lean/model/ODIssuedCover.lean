import ODIssuedBlank

/-! Windows are determined by grant numbers within one iteration.
One reading lane suffices to continue. Each paying owner must then have
seen a zero somewhere in this same window, possibly on different rows. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
open Q1.OccurrenceDelivery.SourceCall.Retry
open Q1.Progress.Evening (AtRead)
open Viability (phase blank)
open N9.CoordinatorWindow.Projected (activeLane)
open CommVerify.EventGraph (Execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 5100000

variable {B : Launch} {v : Pair.Trace B} {g : Crew.Dispatch} {c d : D} {i j : Nat}
    {l : L} {r : R} {X : Execution Pulse.Node Nat}


def Window (g : Crew.Dispatch) (c d : D) (i j : Nat) (r : R) : Prop :=
  j ≤ i ∧ g j = some (coord c d) ∧ count g c d j % 17 = 2*r.val ∧
    count g c d j / 17 = count g c d i / 17

def Seen (g : Crew.Dispatch) (p : Reads) (c d : D) (i : Nat) (l : L) : Prop :=
  ∃ j r, Window g c d i j r ∧ p c d j r l

def Match (g : Crew.Dispatch) (p : Reads) (c d : D) (i : Nat) : Prop :=
  ∀ l, Seen g p c d i l → ∀ s : S, Seen g p c d i (activeLane s)

def Guarded (v : Pair.Trace B) (g : Crew.Dispatch) (p : Reads) : Prop :=
  ∀ c d i, Probe v g c d i 7 → Match g p c d i

variable {p : Reads}

theorem ofWindow (live : (reg v c d i).exited = false) (inRange : Window g c d i j r) :
    Probe v g c d j r :=
  ⟨inRange.2.1,liveBefore live inRange.1,inRange.2.2.1⟩

theorem existsRow (last : Probe v g c d i 7) (r : R) :
    ∃ j, Window g c d i j r ∧ ∀ k, Window g c d i k r → k = j := by
  have found : ∃ j, Window g c d i j r := by
    by_cases eq : r = 7
    · subst r; exact ⟨i,Nat.le_refl _,last.1,last.2.2,rfl⟩
    have lt : r.val < (7 : R).val := by
      have neq : r.val ≠ (7 : R).val := fun e => eq (Fin.ext e)
      have small : r.val < 8 := r.isLt
      change r.val ≠ 7 at neq
      change r.val < 7; omega
    obtain ⟨j,prev,rest⟩ := (beforeRow last).mpr lt
    exact ⟨j,Nat.le_of_lt prev,rest⟩
  obtain ⟨j,w⟩ := found
  refine ⟨j,w,?_⟩
  rintro k ⟨_,on,tag,same⟩
  obtain ⟨_,on',tag',same'⟩ := w
  exact issuedUnique on on' (by omega)

theorem seenSplit (hit : Probe v g c d i r) :
    Seen g p c d i l ↔ (¬ Quiet g p c d i l) ∨ p c d i r l := by
  constructor
  · rintro ⟨j,a,⟨le,on,tag,same⟩,read⟩
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · have eq : a = r := Fin.ext (by have := hit.2.2; omega)
      exact .inr (eq ▸ read)
    exact .inl (fun h => h j a ⟨lt,on,tag,same⟩ read)
  rintro (past|now)
  · apply Classical.byContradiction
    intro none
    exact past fun j a h yes => none ⟨j,a,⟨Nat.le_of_lt h.1,h.2⟩,yes⟩
  exact ⟨i,r,⟨Nat.le_refl _,hit.1,hit.2.2,rfl⟩,now⟩

theorem blankAfter (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (hit : Probe v g c d i r) (l : L) :
    blank (reg v c d (i+1)) l = true ↔ ¬ Seen g (Raw v) c d i l := by
  rw [nextBlank cold f hit,blankIff cold f hit.2.1,seenSplit hit]
  exact ⟨fun h a => a.elim (fun b => b h.1) h.2,
    fun h => ⟨Classical.byContradiction (fun a => h (.inl a)),fun b => h (.inr b)⟩⟩

theorem seenLog (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (log : Poll.Stream v X) (live : (reg v c d i).exited = false) (l : L) :
    Seen g (Low X) c d i l ↔ Seen g (Raw v) c d i l := by
  constructor
  · rintro ⟨j,a,w,read⟩
    exact ⟨j,a,w,(lowIff cold f log (ofWindow live w) l).mp read⟩
  rintro ⟨j,a,w,read⟩
  exact ⟨j,a,w,(lowIff cold f log (ofWindow live w) l).mpr read⟩

theorem matchIff {b : Scanner} (facts : ∀ l, blank b l = true ↔ ¬ Seen g p c d i l) :
    Match g p c d i ↔ Viability.Aligned b := by
  constructor
  · intro ok s empty l
    exact (facts l).mpr fun hit => (facts _).mp empty (ok l hit s)
  intro ok l hit s
  exact Classical.byContradiction fun none =>
    (facts l).mp (ok s ((facts _).mpr none) l) hit

theorem alignedRaw (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (hit : Probe v g c d i r) :
    Match g (Raw v) c d i ↔ Viability.Aligned (reg v c d (i+1)) :=
  matchIff (blankAfter cold f hit)

theorem alignedLog (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (log : Poll.Stream v X) (hit : Probe v g c d i r) :
    Match g (Low X) c d i ↔ Viability.Aligned (reg v c d (i+1)) :=
  matchIff fun l => (blankAfter cold f hit l).trans
    (not_congr (seenLog cold f log hit.2.1 l).symm)

#assert_proof_axioms existsRow
#assert_proof_axioms seenSplit
#assert_proof_axioms blankAfter
#assert_proof_axioms alignedRaw
#assert_proof_axioms alignedLog
#print axioms alignedRaw
#print axioms alignedLog
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
