import EVWaiting

/-! Transport and both copy engines distinguished from instruction
scheduling, visibility and legality. These equivalences need neither
a finished prefix nor a fair extension. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Transit
open CommVerify.DeepEP.Normal
open WireLog (cutAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

variable {B : Launch} {v : Pair.Trace B} (c : D)
local notation "ch" => v.channel c

def Copied (v : Pair.Trace B) (c : D) :=
  ∀ i d r,
    (∀ b, (cutAt v i).forwardCopy c d r = some b →
      ∃ j, Completes (fun n => (cutAt v n).forwardCopy c d r)
        (fun n => (v.channel c).site n = .waitCopy d r) i b j) ∧
    (∀ q, (cutAt v i).receiverCopy c d r = some q →
      ∃ j, Completes (fun n => (cutAt v n).receiverCopy c d r)
        (fun n => (v.channel c).site n = .finishRead d r) i q j)

theorem copies (fair : (ch).FairKind .copy) : Copied v c := by
  intro i d r
  constructor
  · intro b pending
    refine waiting (active := fun n => ((ch).state n).waiting (B.slice c) (.waitCopy d r))
      ?_ (fun _ a b => ownerKeep a b) (fun _ a b => ownerClear a b)
      (fair _ rfl) pending
    intro n hit
    apply (WireLog.forwardCopy_waiting_iff v n c d r).mp
    rw [hit]
    rfl
  intro q pending
  refine waiting (active := fun n => ((ch).state n).waiting (B.slice c) (.finishRead d r))
    ?_ (fun _ a b => receiverKeep a b) (fun _ a b => receiverClear a b)
    (fair _ rfl) pending
  intro n hit
  change ((cutAt v n).receiverCopy c d r).isSome = true
  rw [hit]
  rfl

theorem ofCopied (done : Copied v c) : (ch).FairKind .copy := by
  intro k kind n waits
  cases k <;> try contradiction
  case waitCopy d r =>
    have w := (WireLog.forwardCopy_waiting_iff v n c d r).mpr (waits n (Nat.le_refl _))
    cases eq : (cutAt v n).forwardCopy c d r with
    | none => simp [eq] at w
    | some b =>
      obtain ⟨j,ok⟩ := (done n d r).1 b eq
      exact ⟨j,ok.1,ok.2.1⟩
  case finishRead d r =>
    have w : ((cutAt v n).receiverCopy c d r).isSome = true := waits n (Nat.le_refl _)
    cases eq : (cutAt v n).receiverCopy c d r with
    | none => simp [eq] at w
    | some q =>
      obtain ⟨j,ok⟩ := (done n d r).2 q eq
      exact ⟨j,ok.1,ok.2.1⟩

theorem copies_iff : (ch).FairKind .copy ↔ Copied v c := ⟨copies c,ofCopied c⟩

structure Scheduled (v : Pair.Trace B) : Prop where
  instruction : ∀ c, (v.channel c).FairKind .instruction
  transport : ∀ c, Served v c
  copy : ∀ c, Copied v c

theorem retry (h : Scheduled v) : RetryService v := by
  intro c k n wait
  have offers : (v.channel c).Offered k := by
    cases e : k.kind with
    | instruction => exact h.instruction c k e
    | transport => exact ofServed c (h.transport c) k e
    | copy => exact ofCopied c (h.copy c) k e
  obtain ⟨i,le,hit⟩ := offers n wait
  have here : (v.offer i).channel = c := by
    apply chooseBusy
    intro quiet
    have pending := wait i le
    rw [← hit,quiet] at pending
    exact pending
  rw [Run.site,chosenOffer here] at hit
  exact ⟨i,le,here,hit⟩

theorem services (cold : v.state 0 = Pair.initial B) : Scheduled v ↔ RetryService v :=
  ⟨retry,fun h => ⟨fun a => h.each a _,fun a => transport cold a (h.each a _),
    fun a => copies a (h.each a _)⟩⟩

theorem fair (cold : v.state 0 = Pair.initial B) :
    v.Fair ↔ Scheduled v ∧ SettledSamples v :=
  (rawFair_iff v).trans (and_congr_left fun _ => (services cold).symm)

#assert_proof_axioms copies
#assert_proof_axioms ofCopied
#assert_proof_axioms copies_iff
#assert_proof_axioms retry
#assert_proof_axioms services
#assert_proof_axioms fair
#print axioms services
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Transit
