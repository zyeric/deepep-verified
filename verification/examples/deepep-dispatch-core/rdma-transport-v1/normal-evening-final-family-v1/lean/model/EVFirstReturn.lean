import EVWireFront
import EVFundedVersion

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open WireBridge
open Extra.Fifo (Cross)
open WireLog
set_option maxRecDepth 65536
set_option maxHeartbeats 670000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable {c : D} {q cut land send close report pack issue applyAt read request amount : Nat}
    {x y : Checks p}
local notation "rule" => Join.guarded u h.cold p m
local notation "orig" => Join.witness z p
local notation "mx0" => _root_.W2.Mask.execution
local notation "mp0" => _root_.W2.Mask.program

abbrev appliedPrefix (v : Pair.Trace B) (c d : D) (s : S) (k : Nat) :=
  (Word.credit d s).value ((v.channel c).cut k)

/-- cut is a transition index. cut=m represents no such transition
inside the call. No flush past m is postulated. -/
structure ReturnAt (v : Pair.Trace B) (m : Nat) (c d : D) (s : S) (q cut : Nat) : Prop where
  endBound : cut ≤ m
  exact : ∀ k, k ≤ m → (Pulse.covers v m k c (.credit d s) q ↔ cut < k)
  boundary : cut < m → Cross (appliedPrefix v c d s) cut q
  residual : cut = m ↔ appliedPrefix v c d s m ≤ q

theorem returnAt (cold : v.state 0 = Pair.initial B) (m : Nat) (c d : D) (s : S) (q : Nat) :
    ∃ cut, ReturnAt v m c d s q cut := by
  have mono (j k : Nat) (le : j ≤ k) : appliedPrefix v c d s j ≤ appliedPrefix v c d s k :=
    Evening.monotone (v.channel c) (.credit d s) le
  have seen (k : Nat) (le : k ≤ m) :
      Pulse.covers v m k c (.credit d s) q ↔ q < appliedPrefix v c d s k :=
    Pulse.covers_iff le
  by_cases paid : q < appliedPrefix v c d s m
  · have zero : appliedPrefix v c d s 0 = 0 := by
      rw [appliedPrefix,Q1.Progress.Run.cut,Native.coldChannel v cold c]
      rfl
    obtain ⟨j,lt,hit⟩ := Extra.Fifo.find zero paid
    refine ⟨j,Nat.le_of_lt lt,?_,fun _ => hit,
      ⟨fun eq => False.elim (Nat.ne_of_lt lt eq),fun le => False.elim (Nat.not_le_of_gt paid le)⟩⟩
    intro k le
    exact (seen k le).trans ⟨Output.crosses mono hit,
      fun hi => Nat.lt_of_lt_of_le hit.2 (mono (j+1) k hi)⟩
  refine ⟨m,Nat.le_refl _,?_,fun h => False.elim (Nat.lt_irrefl _ h),
    ⟨fun _ => Nat.le_of_not_gt paid,fun _ => rfl⟩⟩
  intro k le
  exact (seen k le).trans ⟨fun lt => False.elim (paid (Nat.lt_of_lt_of_le lt (mono k m le))),
    fun hi => False.elim (Nat.not_lt_of_ge le hi)⟩

theorem returnOnly {l : Nat} (a : ReturnAt v m c d s q cut) (b : ReturnAt v m c d s q l) :
    cut = l := by
  have eq (k : Nat) (le : k ≤ m) := (a.exact k le).symm.trans (b.exact k le)
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun lt => Nat.lt_irrefl _ ((eq cut a.endBound).mpr lt))
  exact Nat.le_of_not_gt (fun lt => Nat.lt_irrefl _ ((eq l b.endBound).mp lt))

#assert_proof_axioms returnAt
#assert_proof_axioms returnOnly
#print axioms returnOnly
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
