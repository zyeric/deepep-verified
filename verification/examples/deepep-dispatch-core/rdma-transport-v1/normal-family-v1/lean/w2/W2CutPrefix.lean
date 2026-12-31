import EAMonitorFullProvider
import EBEvening

/-! Prefix facts for the specified run. The first group needs neither
a successful continuation nor a complete source of read samples. -/
namespace Q1.Progress.Output.Dispatch.W2Cut
open CommVerify.DeepEP.Normal
open Q1.Progress.Output.Evening
set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {B : Launch} {v : Pair.Trace B} {n m i : Nat} {d : D} {r : R}
    {e : Item} {t : Clocks}

private theorem appends {α : Type} (f : Nat → List α)
    (step : ∀ k, ∃ more, f (k+1) = f k ++ more) (le : n ≤ m) :
    List.IsPrefix (f n) (f m) := by
  induction le with
  | refl => exact ⟨[],List.append_nil _⟩
  | @step k _ ih =>
    obtain ⟨more,eq⟩ := step k
    exact ih.trans ⟨more,eq.symm⟩

/-- The raw input and each projected history only grow by appending.
This includes rejected, delayed, and stalled traces. Raw attempts may
continue growing after the effective histories have stopped. -/
theorem histories (v : Pair.Trace B) (le : n ≤ m) (c d : D) (s : S) (r : R) :
    List.IsPrefix ((List.range n).map v.offer) ((List.range m).map v.offer) ∧
    List.IsPrefix (Sender.tape (v.channel c) d s n) (Sender.tape (v.channel c) d s m) ∧
    List.IsPrefix (Port.grants v c d s n) (Port.grants v c d s m) ∧
    List.IsPrefix (Walk.batches (v.channel c) d r n) (Walk.batches (v.channel c) d r m) ∧
    List.IsPrefix (Reserve.rows (v.channel c) d r n) (Reserve.rows (v.channel c) d r m) := by
  refine ⟨appends (fun k => (List.range k).map v.offer) ?_ le,
    appends (Sender.tape (v.channel c) d s) (fun k => ⟨_,Sender.tapeStep (v.channel c) d s k⟩) le,
    appends (Port.grants v c d s) (fun k => ⟨_,Sender.chargeStep (v.channel c) d s k⟩) le,
    appends (Walk.batches (v.channel c) d r) (fun k => ⟨_,Walk.append (v.channel c) d r k⟩) le,
    appends (Reserve.rows (v.channel c) d r) ?_ le⟩
  · intro k
    exact ⟨[v.offer k],by rw [List.range_succ,List.map_append,List.map_singleton]⟩
  · intro k
    unfold Reserve.rows
    exact ⟨_,Walk.addOne _ k⟩

theorem actual (le : n ≤ m) (row : Actual v d r n e) : Actual v d r m e :=
  ⟨row.member,row.locate,row.action,
    Nat.lt_of_lt_of_le row.consumed (takenMono (v.channel e.point.channel) d r n m le)⟩

theorem keepLine (le : n ≤ m) (row : Line v d r n e t) : Line v d r m e t :=
  ⟨actual le row.observed,row.token,row.installation,row.installed,row.wire,row.arrived,
    row.action,row.path,Nat.lt_of_lt_of_le row.ended le⟩

/-- The stop field is meaningful only once j was consumed. An unstamped
zero on a pending row need not remain zero. -/
theorem keepStop {a : Input} {u : Run a} {j : Nat} (cold : u.state 0 = World.initial a)
    (le : n ≤ m) (hit : j < taken u d r n) :
    Receive.stop u d r n j = Receive.stop u d r m j := by
  have init : taken u d r 0 = 0 := by rw [taken,cold]; rfl
  obtain ⟨k,before,cross⟩ := Extra.Fifo.find init hit
  exact (Receive.atFinish before cross).trans
    (Receive.atFinish (Nat.lt_of_lt_of_le before le) cross).symm

private theorem optionExt {x y : Option Nat} (same : ∀ j, x = some j ↔ y = some j) : x = y := by
  cases x with
  | some j => exact ((same j).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some j => exact (same j).mpr rfl

open Q1.Progress.Evening.Monitor.AllWords in
/-- A later cut gives the same first-change lookup even when the original
answer was none. Equality of lookups says nothing about physical RF. -/
theorem lookup (cold : v.state 0 = Pair.initial B) (le : n ≤ m)
    (hi : i < n) (c : D) (w : Word) (lane : L) :
    ((atTime v n).ledger.book c w).lookup ((v.channel c).values i w lane) =
      ((atTime v m).ledger.book c w).lookup ((v.channel c).values i w lane) := by
  apply optionExt
  intro j
  exact (past cold (Nat.le_of_lt hi) c w lane j).trans
    (past cold (Nat.le_trans (Nat.le_of_lt hi) le) c w lane j).symm

theorem restrict (supply : Q1.Progress.Evening.Provider v m) (le : n ≤ m) :
    Q1.Progress.Evening.Provider v n :=
  Q1.Progress.Evening.provide supply.cold
    (fun k h => (Q1.Progress.Evening.full_iff supply.cold m).mpr
      ⟨supply.accepted,supply.words⟩ k (Nat.lt_of_lt_of_le h le))

/-- One-step acceptance reduces to the old finite certificate and the
checks of this tick. No all-cuts or fairness premise occurs here. -/
theorem next_iff (v : Pair.Trace B) (n : Nat) :
    Q1.Progress.Evening.Provider v (n+1) ↔
      Q1.Progress.Evening.Provider v n ∧ Q1.Progress.Evening.FullStep v n := by
  constructor
  · intro p
    exact ⟨restrict p (Nat.le_succ n),
      (Q1.Progress.Evening.full_iff p.cold (n+1)).mpr
        ⟨p.accepted,p.words⟩ n (Nat.lt_succ_self _)⟩
  · rintro ⟨p,edge⟩
    apply Q1.Progress.Evening.provide p.cold
    intro k lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prev|rfl
    · exact (Q1.Progress.Evening.full_iff p.cold n).mpr ⟨p.accepted,p.words⟩ k prev
    · exact edge

#assert_proof_axioms histories
#assert_proof_axioms actual
#assert_proof_axioms keepLine
#assert_proof_axioms keepStop
#assert_proof_axioms lookup
#assert_proof_axioms restrict
#assert_proof_axioms next_iff
#print axioms next_iff
end Q1.Progress.Output.Dispatch.W2Cut
