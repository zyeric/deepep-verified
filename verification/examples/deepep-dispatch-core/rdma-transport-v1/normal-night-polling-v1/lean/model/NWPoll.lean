import NWPosting

/-! Causal delivery for recurring effective loads, with no requirement
that each sample be the most recent one. Neither side asks for progress
of a site that is never selected. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent Program)
open Q1.Progress.Evening (AtRead Backed Birth monotone)
open Pulse (Node Reads Writes clock key number live source)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {c : D} {w : Word} {l : L} {n i j t : Nat} {a b r : Node}

/-- There is always a strict version (possibly zero) behind a state
value, even when the state traversed a plateau. -/
theorem atState (v : Pair.Trace B) (c : D) (w : Word) (i : Nat) :
    ∃ j, j ≤ i ∧ Written v (.put c w j) ∧
      w.value ((v.channel c).cut j) = w.value ((v.channel c).cut i) := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,⟨Nat.le_refl _,fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl⟩
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le (monotone (v.channel c) w (Nat.le_succ i)) with lt | eq
    · exact ⟨i+1,Nat.le_refl _,Pulse.signal_iff.mpr ⟨Nat.lt_succ_self _,lt⟩,rfl⟩
    obtain ⟨j,le,wr,was⟩ := ih
    exact ⟨j,Nat.le_succ_of_le le,wr,was.trans eq⟩

def Often (v : Pair.Trace B) (c : D) (w : Word) (l : L) :=
  ∀ t, ∃ i, t ≤ i ∧ AtRead (v.channel c) i w l

def Arrivals (v : Pair.Trace B) (X : Execution Node Nat) :=
  ∀ c w l, Often v c w l → ∀ j, 0 < j → Written v (.put c w j) →
    ∃ t, ∀ i, t ≤ i → AtRead (v.channel c) i w l →
      X.cause (.put c w j) (.get c w i l)

/-- The lower bound follows from the chronological issued order and the
from-read cycle rule. The row for the initial version uses no delivery. -/
theorem Stream.atLeast (s : Stream v X) (ask : AtRead (v.channel c) i w l)
    (le : j ≤ i) (post : Written v (.put c w j))
    (ack : 0 < j → X.cause (.put c w j) (.get c w i l)) :
    w.value ((v.channel c).cut j) ≤ (v.channel c).values i w l := by
  obtain ⟨d,src,rf,_⟩ := s.version (c := c) ask
  rw [← src.value]
  apply monotone
  apply Nat.le_of_not_gt
  intro lt
  have ok := s.cuts (i+1)
  have ask0 : Reads v (i+1) (.get c w i l) := ⟨Nat.lt_succ_self _,ask⟩
  have rd : (issuer v (i+1)).access (.get c w i l) = .read := Pulse.rd.mpr ask0
  have wr : Writes v (i+1) (.put c w j) := writeAt.mpr ⟨Nat.le_succ_of_le le,post⟩
  have hit : (part v X (i+1)).cause (.put c w j) (.get c w i l) :=
    ⟨⟨Nat.le_succ_of_le le,.inl wr⟩,⟨Nat.le_refl _,.inr ask0⟩,
      ack (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)⟩
  apply ok.noOlderSource rd hit
  change (part v X (i+1)).coherence (X.readsFrom (.get c w i l)) _
  have used : Writes v (i+1) (X.readsFrom (.get c w i l)) := Pulse.wr.mp (ok.rfIsWrite rd)
  rw [rf] at used ⊢
  exact chronology ok used wr rfl lt

theorem visible (s : Stream v X) (arrive : Arrivals v X) (c : D) :
    (v.channel c).Visible := by
  intro w l stable
  by_cases often : Often v c w l
  · obtain ⟨a,tail⟩ := stable
    obtain ⟨j,le,ver,atA⟩ := atState v c w a
    have service : ∃ t, ∀ i, t ≤ i → AtRead (v.channel c) i w l → 0 < j →
        X.cause (.put c w j) (.get c w i l) := by
      by_cases pos : 0 < j
      · obtain ⟨t,push⟩ := arrive _ _ _ often j pos ver
        exact ⟨t,fun i hi read _ => push i hi read⟩
      exact ⟨0,fun _ _ _ h => (pos h).elim⟩
    obtain ⟨t,seen⟩ := service
    refine ⟨max t a,?_⟩
    intro i hi ask
    apply Nat.le_antisymm (Q1.Progress.Evening.Interval.upper _ _ _ _)
    have eq : w.value ((v.channel c).cut j) = w.value ((v.channel c).cut i) :=
      atA.trans (tail a i (Nat.le_refl _) (by omega))
    rw [← eq]
    exact s.atLeast (c := c) ask (by omega) ver (seen i (by omega) ask)
  apply Classical.byContradiction
  intro missing
  apply often
  intro t
  apply Classical.byContradiction
  intro never
  exact missing ⟨t,fun i hi ask => (never ⟨i,hi,ask⟩).elim⟩

/-- In any such fixed graph, delivery to recurring loads is necessary
as well. Chronological writer edges precede the actual synchronizing
source. The underlying run settles by bounded monotone progress. -/
theorem arrivalsOfVisible (s : Stream v X) (vis : ∀ c, (v.channel c).Visible) :
    Arrivals v X := by
  intro c w l _ j pos wr
  obtain ⟨t,late⟩ := vis c w l ((v.channel c).settles.of_eq
    (fun _ _ eq => congrArg (fun q => w.value q) eq))
  refine ⟨max j t,?_⟩
  intro i hi ask
  obtain ⟨d,src,_,edge⟩ := s.version (c := c) ask
  have le : j ≤ d := by
    apply Nat.le_of_not_gt
    intro gt
    have bad := wr.2 d gt
    change w.value ((v.channel c).cut d) < w.value ((v.channel c).cut j) at bad
    rw [src.value,late i (by omega) ask] at bad
    exact Nat.not_lt_of_le (monotone _ _ (show j ≤ i by omega)) bad
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · have ok := s.cuts (i+1)
    have a : Writes v (i+1) (.put c w j) := writeAt.mpr ⟨show j ≤ i+1 by omega,wr⟩
    have b : Writes v (i+1) (.put c w d) :=
      ⟨Nat.le_succ_of_le src.earlier,fun x hx => Nat.lt_of_lt_of_eq (src.first x hx) src.value.symm⟩
    have into : (part v X (i+1)).cause (.put c w d) (.get c w i l) :=
      ⟨⟨Nat.le_succ_of_le src.earlier,.inl b⟩,
        ⟨Nat.le_refl _,.inr ⟨Nat.lt_succ_self _,ask⟩⟩,edge⟩
    exact (ok.causeTrans (issued ok a b rfl pos lt) into).2.2
  exact edge

theorem arrivals_iff (s : Stream v X) : Arrivals v X ↔ ∀ c, (v.channel c).Visible :=
  ⟨visible s,arrivalsOfVisible s⟩

#assert_proof_axioms atState
#assert_proof_axioms Stream.atLeast
#assert_proof_axioms visible
#assert_proof_axioms arrivalsOfVisible
#assert_proof_axioms arrivals_iff
#print axioms arrivals_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
