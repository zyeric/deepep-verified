import EVPulseTransfer

/-! Progress reported by control versions exactly matches the selected
native counter. Incomplete prefixes may have nonempty queues, failed
attempts and outstanding unreclaimed tickets. No completion, eventuality
or historical-read assumption is needed here. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
open WireLog
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
variable {B : Launch} {v : Pair.Trace B} {n i k q : Nat} {c d : D} {w : Word} {s : S}

def covers (v : Pair.Trace B) (n k : Nat) (c : D) (w : Word) (q : Nat) :=
  ∃ j, live v n k (.put c w j) ∧ q < number v (.put c w j)

theorem covers_iff (le : k ≤ n) :
    covers v n k c w q ↔ q < w.value ((cutAt v k).counters c) := by
  change covers v n k c w q ↔ q < w.value ((v.channel c).cut k)
  constructor
  · rintro ⟨j,seen,lt⟩
    exact Nat.lt_of_lt_of_le lt (Evening.monotone (v.channel c) w seen.1)
  intro lt
  induction k with
  | zero =>
    have init : Writes v n (.put c w 0) := ⟨Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    exact ⟨0,⟨Nat.le_refl _,.inl init⟩,lt⟩
  | succ k ih =>
    by_cases prev : q < w.value ((v.channel c).cut k)
    · obtain ⟨j,a,b⟩ := ih (Nat.le_trans (Nat.le_succ k) le) prev
      exact ⟨j,⟨Nat.le_trans a.1 (Nat.le_succ k),a.2⟩,b⟩
    have signal : Writes v n (.put c w (k+1)) :=
      signal_iff.mpr ⟨le,Nat.lt_of_le_of_lt (Nat.le_of_not_gt prev) lt⟩
    exact ⟨k+1,⟨Nat.le_refl _,.inl signal⟩,lt⟩

theorem waitingData (le : k ≤ n) :
    (cutAt v k).data c d s ≠ [] ↔
    ∃ q, q < (((cutAt v k).counters c).link d s).sent ∧
      ¬covers v n k c (.published d s) q := by
  refine Iff.trans (data_pending_iff v k c d s) ?_
  exact ⟨fun lag => ⟨_,lag,fun hit => Nat.lt_irrefl _ ((covers_iff le).mp hit)⟩,
    fun ⟨_,lt,miss⟩ => Nat.lt_of_le_of_lt (Nat.le_of_not_gt
      (fun hit => miss ((covers_iff le).mpr hit))) lt⟩

theorem waitingGrant (le : k ≤ n) :
    (cutAt v k).grants c d s ≠ [] ↔
    ∃ q, q < (((cutAt v k).counters c).link d s).issued ∧
      ¬covers v n k c (.credit d s) q := by
  refine Iff.trans (credit_pending_iff v k c d s) ?_
  exact ⟨fun lag => ⟨_,lag,fun hit => Nat.lt_irrefl _ ((covers_iff le).mp hit)⟩,
    fun ⟨_,lt,miss⟩ => Nat.lt_of_le_of_lt (Nat.le_of_not_gt
      (fun hit => miss ((covers_iff le).mpr hit))) lt⟩

theorem protectedRdma (le : k ≤ n) :
    (cutAt v k).RdmaUnreclaimed c d s q ↔
      covers v n k c (.published d s) q ∧ ¬covers v n k c (.credit d s) q := by
  rw [covers_iff le,covers_iff le]
  exact ⟨fun a => ⟨a.2,Nat.not_lt_of_ge a.1⟩,fun a => ⟨Nat.le_of_not_gt a.2,a.1⟩⟩

/-- A contended mark remains a real occurrence even though it contributes
neither a read nor a post-version, on any channel. -/
theorem contended {t : Nat} (lost : (stepView v i).FailedCAS B s t d) (n : Nat) :
    v.state (i+1) = v.state i ∧
    (∀ lane, (stepView v i).read B lane = none) ∧
    (∀ c w l, ¬ Reads v n (.get c w i l)) ∧
    ∀ c w, ¬ Writes v n (.put c w (i+1)) := by
  have same := (stutters_iff v i).mp (failedCAS_stutters v i s t d lost)
  have quiet (lane : L) : (stepView v i).read B lane = none := by
    apply (StepView.noRead_iff _ _ _).mpr
    unfold StepView.asked
    rw [lost.1]
    rfl
  refine ⟨same,quiet,?_,?_⟩
  · intro a word l asked
    have explicit := (stepRead v n i a word l (number v (.get a word i l))).mp
      ⟨rd.mpr asked,rfl⟩
    rw [quiet l] at explicit
    cases explicit.2.2
  · intro a word written
    have rising := (signal_iff.mp written).2
    change word.value ((v.state i a).cut (B.slice a)) <
      word.value ((v.state (i+1) a).cut (B.slice a)) at rising
    rw [same] at rising
    exact Nat.lt_irrefl _ rising

#assert_proof_axioms covers_iff
#assert_proof_axioms waitingData
#assert_proof_axioms waitingGrant
#assert_proof_axioms protectedRdma
#assert_proof_axioms contended
#print axioms contended
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
