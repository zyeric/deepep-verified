import EVPulseStatus
import EVWireCheck
import EVWireHead

/-! Distinguish data progress, the native inboxes and externally
visible reclamation, on every cut of the same execution. A terminal
trace need not return credit for the final four RDMA tickets. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open WireLog
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {c d : D} {s : S} {r : R} {x : Checks p}
    {q t send land i close report pack : Nat}

private theorem crossedAt {f : Nat → Nat} {j q k : Nat} (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (step : Extra.Fifo.Cross f j q) : q < f k ↔ j < k :=
  ⟨crosses mono step,fun lt => Nat.lt_of_lt_of_le step.2 (mono _ _ lt)⟩

/-- Explicitly use the physical landing of this check's actual mask
writer, not the distinct logical posting at the reservation tick. -/
theorem protectedAt
    (rec0 : CheckRecord z p (Join.guarded u h.cold p n) (Join.witness z p) H Y x d c s r q t send land i close report)
    (window : InspectionWindow z p (Join.witness z p) H x d c s q t pack land i)
    (le : k ≤ n) :
    (cutAt v k).RdmaUnreclaimed c d s q ↔
      Live z p k (.inl (H x)) ∧
      ¬ ∃ j, slice z p k (.inr (.put c (.credit d s) j)) ∧
        q < Pulse.number v (.put c (.credit d s) j) := by
  rw [Pulse.protectedRdma le,window.physical k]
  refine and_congr ?_ Iff.rfl
  rw [Pulse.covers_iff le]
  exact crossedAt (fun _ _ le => (((v.channel c).grows le).link d s).published)
    rec0.actual.path.covers

theorem protectedDuring
    (rec0 : CheckRecord z p (Join.guarded u h.cold p n) (Join.witness z p) H Y x d c s r q t send land i close report)
    (after : i ≤ k) (before : k ≤ report) :
    (cutAt v k).RdmaUnreclaimed c d s q ∧
    ¬Pulse.covers v n k c (.credit d s) q := by
  obtain ⟨lo,hi,_⟩ := rec0.actual.path.current k after before
  have safe : (cutAt v k).RdmaUnreclaimed c d s q := ⟨lo,hi⟩
  have le := Nat.le_trans before (Nat.le_of_lt rec0.actual.path.clocks.2.2.2.2)
  exact ⟨safe,((Pulse.protectedRdma le).mp safe).2⟩

theorem nvlProtectedAt {row : Visit v d n} {tick : Nat} (life : Life z p H Y row)
    (edge : HeadPublication z p H row tick) (k : Nat) :
    (cutAt v k).NvlUnreclaimed row.row.item.point.channel d row.row.r row.row.item.point.index ↔
      Live z p k (node z p row .finish) ∧
      ¬slice z p k (.inr (headAt row.row.item.point.channel d row.row.r tick)) := by
  let a := v.channel row.row.item.point.channel
  have reclaimed := crossedAt (k := k)
    (fun _ _ le => Evening.monotone a (.nvlHead d row.row.r) le) edge.crossed
  have received := crossedAt (k := k) (takenMono a d row.row.r) row.line.path.finish
  have active : slice z p k (.inr (headAt row.row.item.point.channel d row.row.r tick)) ↔
      tick < k := by
    change Pulse.live v n k (headAt _ _ _ tick) ↔ _
    exact ⟨fun hit => hit.1,fun lt => ⟨lt,.inl edge.edge.1⟩⟩
  rw [active,life.dates .finish k]
  exact ⟨fun e => ⟨received.mp e.2,fun gt => Nat.not_lt_of_ge e.1 (reclaimed.mpr gt)⟩,
    fun e => ⟨Nat.le_of_not_gt (fun gt => e.2 (reclaimed.mp gt)),received.mpr e.1⟩⟩

#assert_proof_axioms protectedAt
#assert_proof_axioms protectedDuring
#assert_proof_axioms nvlProtectedAt
#print axioms nvlProtectedAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
