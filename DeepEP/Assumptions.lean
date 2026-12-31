import DeepEP.Protocol
import ODJointSupply
import ODIssuedCover

/-! 3. Which runs does the claim cover?

The arrays provide the data, not the schedule. A poll graph records
which writes the polling reads observed. The four requirements below
constrain that graph and the execution of the model. -/
namespace DeepEP
set_option autoImplicit false
open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.OccurrenceDelivery Q1.OccurrenceDelivery.LayoutSource
open Q1.OccurrenceDelivery.SourceCall
open ClockMachine.Sweep.Issued (Guarded Raw)

abbrev PollGraph := Execution Pulse.Node Nat
abbrev Schedule := Retry.Crew.Dispatch

/-- Each rank owns the same positive number of experts, at most 64. -/
theorem expertBounds (E : Nat) :
    Tensor.Guards E ↔ 0 < E ∧ E % 16 = 0 ∧ E / 16 ≤ 64 := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,c⟩

/-- The signed 64-bit ID is either padding or an in-range global ID.
    The theorem preserves the weight bits and does not compute scores. -/
def ValidInput (a : Tensor.Arrays) (E : Nat) : Prop :=
  ∀ s t, t < a.length s → ∀ k : Pos,
    let id := (a.id s (t * 4 + k.val)).toInt
    id = -1 ∨ 0 ≤ id ∧ id < E

def Conditions {B : Launch} (v : Pair.Trace B) (X : PollGraph) (d : Schedule) : Prop :=
  -- 1. Read sources, values, visible write order and local causal edges.
  ((Poll.Whole.Matches v X ∧ Poll.Whole.LocalEdges v X) ∧
   -- 2. An owner is scheduled if the watched request persists.
   Retry.Crew.Head.PersistentAsk v d ∧
   -- 3. Bound misses of a noninitial publication per recurring reader.
   Poll.Misses.RecurringQuota v) ∧
  -- 4. At row 7, if any lane saw a live row in this scan, both
  -- designated lanes saw a live row. They may have seen different rows.
  Guarded v d (Raw v)

end DeepEP
