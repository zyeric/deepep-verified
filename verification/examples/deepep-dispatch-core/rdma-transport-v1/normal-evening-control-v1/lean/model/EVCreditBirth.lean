import BClock
import EARead

/-! A credit receipt and an all-word history from the same Pair.Trace
identify one strictly increasing credit application. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve

open Q1.Progress.Evening (AtRead Backed Birth monotone)
open N9.CoordinatorWindow.Projected (activeLane)

structure CreditBirth {B : Launch} (v : Pair.Trace B) (c d : D) (s : S)
    (t pack issue applyAt read amount : Nat) : Prop where
  asked : AtRead (v.channel c) read (.credit d s) (activeLane d)
  value : (v.channel c).values read (.credit d s) (activeLane d) =
    Native.cache (v.channel c) d s t (pack+1)
  amountValue : amount = (v.channel c).values read (.credit d s) (activeLane d)
  birth : Birth (v.channel c) read (.credit d s) (activeLane d) (applyAt+1)
  unique : ∀ k, Birth (v.channel c) read (.credit d s) (activeLane d) k → k = applyAt+1
  clock : issue < applyAt ∧ applyAt < read ∧ read ≤ pack
  grant : Native.Covering (v.channel c) d s issue applyAt amount amount
  chosen : Native.Joint.Chosen v c issue ∧ Native.Joint.Chosen v c applyAt ∧
    Native.Joint.Chosen v c read ∧ Native.Joint.Chosen v c pack

variable {B : Launch} {v : Pair.Trace B} {c d : D} {s : S}
    {t pack issue applyAt read request amount n : Nat}

theorem receiptCreditBirth
    (bill : Native.Joint.Receipt (v.channel c) d s t pack issue applyAt read request amount)
    (backed : Backed v n) (lt : read < n) :
    CreditBirth v c d s t pack issue applyAt read amount := by
  have asked : AtRead (v.channel c) read (.credit d s) (activeLane d) :=
    bill.sampled.2.1
  have seen : (v.channel c).values read (.credit d s) (activeLane d) =
      Native.cache (v.channel c) d s t (pack+1) :=
    bill.sampled.2.2.1
  have cover := bill.actual.cover
  have lower : (Word.credit d s).value ((v.channel c).cut applyAt) <
      (v.channel c).values read (.credit d s) (activeLane d) := by
    rw [seen]
    exact cover.lower
  have upper : (v.channel c).values read (.credit d s) (activeLane d) ≤ amount := by
    rw [seen]
    exact cover.upper
  have applied : (Word.credit d s).value ((v.channel c).cut (applyAt+1)) = amount :=
    cover.amount.2
  obtain ⟨j, _, fromHistory⟩ := backed c read lt (.credit d s) (activeLane d) asked
  have later : applyAt < j := by
    apply Nat.lt_of_not_ge
    intro early
    have bound := monotone (v.channel c) (.credit d s) early
    rw [fromHistory] at bound
    exact Nat.not_lt_of_ge bound lower
  have amountLe : amount ≤ (v.channel c).values read (.credit d s) (activeLane d) :=
    calc
      amount = (Word.credit d s).value ((v.channel c).cut (applyAt+1)) := applied.symm
      _ ≤ (Word.credit d s).value ((v.channel c).cut j) :=
        monotone (v.channel c) (.credit d s) (Nat.succ_le_of_lt later)
      _ = (v.channel c).values read (.credit d s) (activeLane d) := fromHistory
  have amountValue := Nat.le_antisymm amountLe upper
  have amountCache := amountValue.trans seen
  have born : Birth (v.channel c) read (.credit d s) (activeLane d) (applyAt+1) :=
    ⟨Nat.succ_le_of_lt bill.actual.clocks.1, applied.trans amountValue,
      fun k early => Nat.lt_of_le_of_lt (monotone (v.channel c) (.credit d s)
        (Nat.le_of_lt_succ early)) lower⟩
  have grant : Native.Covering (v.channel c) d s issue applyAt amount amount := by
    simpa only [← amountCache] using cover
  exact ⟨asked,seen,amountValue,born,fun _ other => other.unique born,
    ⟨cover.before,bill.actual.clocks⟩,grant,bill.chosenAt⟩

#assert_proof_axioms receiptCreditBirth
#print axioms receiptCreditBirth
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
