import AHStream
import AHIdentity
import ProgressRouted

/-! Apply the proof to the pinned control input that B generated from
its checked route archive. All channel/destination/source triples have
a fifth ticket. Each destination owns one global history for both
sources and all rows. No device execution follows from this theorem. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

namespace RecordedInput
open Routed (recorded bySource byReader)
abbrev driver := Pair.client recorded

def CoveredAt (c d : D) (n : Nat) :=
  let a := recorded.slice c
  let u := driver.channel c
  let h := real recorded c d
  let p := h.point n
  Coupled u c d n p.atCut p.frames ∧
    (∀ i, Follows (h.point i) (h.point (i+1))) ∧
    (∀ r, (p.atCut.output r).tail = byReader c d r ∧
      (p.atCut.output r).done = byReader c d r ∧ (p.atCut.output r).head = byReader c d r) ∧
    ∀ s, (p.atCut.input s).published = bySource c d s ∧
      ForwardCredit.port (spec a c d s) (p.atCut.input s) = column a (u.state n) c d s ∧
      (column a (u.state n) c d s).Safe 4 ∧
      (∃ token b i, token ∈ a.tokens d s ∧ a.ticket d s token = 4 ∧ b < i ∧
        Crossing u c d s token n b p.frames ∧ Landing u c d s n i 4 0 p.frames ∧
        (∀ r, Generations u c d s r n i 4 0 p.frames)) ∧
      ∀ j q, j < bySource c d s → q < j → q % 4 = j % 4 →
        ∃ i, Landing u c d s n i j q p.frames ∧ ∀ r, Generations u c d s r n i j q p.frames

theorem cover (c d : D) (goal : Complete (recorded.slice c) ((driver.channel c).cut n)) : CoveredAt c d n := by
  let a := recorded.slice c
  let u := driver.channel c
  let h := real recorded c d
  let p := h.point n
  have history := p.paired
  have here := history.snapshot
  refine ⟨history,h.follows,?_,?_⟩
  · intro r
    change (p.atCut.output r).tail = _ ∧ _ ∧ _
    rw [here.outputs,←Routed.counts c d r]
    exact goal.windows d r
  intro s
  obtain ⟨count,four⟩ := Routed.demands c d s
  obtain ⟨same,safe⟩ := projected here (u.sound n) history.path s
  have pub : ((u.state n).wire d s).published = a.total d s := (goal.links d s).2.2.1
  have paid (j q : Nat) (limit : j < a.total d s) (old : q < j) (slot : q % 4 = j % 4) :
      ∃ i, Landing u c d s n i j q p.frames ∧ ∀ r, Generations u c d s r n i j q p.frames := by
    obtain ⟨i,claim⟩ := history.result history.reads goal s limit old slot
    exact ⟨i,claim,history.generations goal claim⟩
  refine ⟨(here.sources s).published.trans (pub.trans count),same,safe,?_,?_⟩
  · obtain ⟨token,mem,ticket⟩ := a.atTicket four
    obtain ⟨b,change⟩ := history.crossing goal mem ticket
    obtain ⟨i,land,rows⟩ := paid 4 0 four (by decide) (by decide)
    have before : b < i := Nat.lt_of_not_ge fun bad =>
      change.still.2 (coveredMono u d s (Nat.succ_le_succ bad) land.installed.fresh.2)
    exact ⟨token,b,i,mem,ticket,before,change,land,rows⟩
  intro j q limit
  exact paid j q (Nat.lt_of_lt_of_eq limit count.symm)

theorem consumed :
    recorded.source = recorded ∧ driver.Fair ∧
    ∃ n, driver.Finished n ∧ (∀ c i, Verdict (driver.channel c) c i) ∧
      (∀ c d, CoveredAt c d n) ∧ ∀ m, n ≤ m → ∀ c d, CoveredAt c d m := by
  obtain ⟨fair,n,done⟩ := Routed.launched
  refine ⟨Routed.sourceSplit,fair,n,done,fun c i => verdict _ rfl c i,fun c d => cover c d (done.complete c),?_⟩
  intro m le c d
  have goal : Complete (recorded.slice c) ((driver.channel c).cut m) := by
    unfold Run.cut
    change Complete _ ((driver.state m c).cut _)
    rw [done.stays _ le]
    exact done.complete c
  exact cover c d goal

end RecordedInput

#assert_proof_axioms RecordedInput.cover
#assert_proof_axioms RecordedInput.consumed
#print axioms RecordedInput.consumed
end Q1.Progress.CreditBridge.Lift
