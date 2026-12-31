import EVTransit
import AMFair

/-! Endpoint-wise delivery on the given trace. Only transport weak
fairness is used, separately for each direction of each channel. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Transit
open Extra.Fifo (submitted landed issued applied)
open WireLog (cutAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 14000000
variable {B : Launch} {v : Pair.Trace B} (cold : v.state 0 = Pair.initial B) (c : D)
local notation "ch" => v.channel c

def Served (v : Pair.Trace B) (c : D) :=
  ∀ k d s x,
    (x ∈ (cutAt v k).data c d s →
      ∃ j, k ≤ j ∧ Extra.Fifo.At (landed (v.channel c) d s) j x ∧
        (v.channel c).site j = .deliver d s ∧
        ∀ r, Extra.Fifo.At (landed (v.channel c) d s) r x → r = j) ∧
    (x ∈ (cutAt v k).grants c d s →
      ∃ j, k ≤ j ∧ Extra.Fifo.At (applied (v.channel c) d s) j x ∧
        (v.channel c).site j = .apply d s ∧
        ∀ r, Extra.Fifo.At (applied (v.channel c) d s) r x → r = j)

include cold in
theorem transport (fair : (ch).FairKind .transport) : Served v c := by
  intro k d s x
  obtain ⟨n,fixed⟩ := (ch).settles
  have flat : Extra.Plateau (ch) (max k n) :=
    ⟨fun j ge => fixed j _ (Nat.le_trans (Nat.le_max_right _ _) ge) (Nat.le_max_right _ _)⟩
  constructor
  · intro mem
    have schedule : (ch).Schedules (.deliver d s) := by
      intro site used
      have e : site = .deliver d s := by simpa [Work.uses] using used
      subst site
      exact fair _ rfl
    obtain ⟨⟨i,lt,start⟩,before⟩ := ((queued cold k).data c d s x).mp mem
    have occurred : ∃ j, j < max k n ∧ Extra.Fifo.At (landed (ch) d s) j x := by
      apply Classical.byContradiction
      intro absent
      exact (flat.noTransport d s).1 schedule (dataWait (((queued cold _).data c d s x).mpr
        ⟨⟨i,Nat.lt_of_lt_of_le lt (Nat.le_max_left _ _),start⟩,absent⟩))
    obtain ⟨j,_,step⟩ := occurred
    refine ⟨j,Nat.le_of_not_lt (fun h => before ⟨j,h,step⟩),step,
      ((Extra.Fifo.effects (ch) d s j).2.1 step.1).1,fun r hit => ?_⟩
    exact Extra.Fifo.unique (fun _ _ le => (((ch).grows le).link d s).published) hit step
  intro mem
  have schedule : (ch).Schedules (.apply d s) := by
    intro site used
    have e : site = .apply d s := by simpa [Work.uses] using used
    subst site
    exact fair _ rfl
  obtain ⟨⟨i,lt,start⟩,before⟩ := ((queued cold k).credit c d s x).mp mem
  have occurred : ∃ j, j < max k n ∧ Extra.Fifo.At (applied (ch) d s) j x := by
    apply Classical.byContradiction
    intro absent
    exact (flat.noTransport d s).2 schedule (grantWait (((queued cold _).credit c d s x).mpr
      ⟨⟨i,Nat.lt_of_lt_of_le lt (Nat.le_max_left _ _),start⟩,absent⟩))
  obtain ⟨j,_,step⟩ := occurred
  refine ⟨j,Nat.le_of_not_lt (fun h => before ⟨j,h,step⟩),step,
    ((Extra.Fifo.effects (ch) d s j).2.2 step.1).1,fun r hit => ?_⟩
  exact Extra.Fifo.unique (fun _ _ le => (((ch).grows le).link d s).applied) hit step

theorem ofServed (serve : Served v c) : (ch).FairKind .transport := by
  intro site kind n waiting
  cases site <;> try contradiction
  case deliver d s =>
    have ne := (WireLog.data_pending_iff v n c d s).mpr (waiting n (Nat.le_refl _))
    cases eq : (cutAt v n).data c d s with
    | nil => exact (ne eq).elim
    | cons x xs =>
      obtain ⟨j,le,_,hit,_⟩ := (serve n d s x).1 (by simp [eq])
      exact ⟨j,le,hit⟩
  case apply d s =>
    have ne := (WireLog.credit_pending_iff v n c d s).mpr (waiting n (Nat.le_refl _))
    cases eq : (cutAt v n).grants c d s with
    | nil => exact (ne eq).elim
    | cons x xs =>
      obtain ⟨j,le,_,hit,_⟩ := (serve n d s x).2 (by simp [eq])
      exact ⟨j,le,hit⟩

include cold in
theorem transport_iff : (ch).FairKind .transport ↔ Served v c :=
  ⟨transport cold c,ofServed c⟩

#assert_proof_axioms transport
#assert_proof_axioms ofServed
#assert_proof_axioms transport_iff
#print axioms transport_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Transit
