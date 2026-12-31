import StickyAdmission
import PollOrbit
import FrequentProof

/-! Fine-grained providers. Each item names the local read obligation
needed for a specific piece of work. No predicate looks at the next
state or a completed control event. -/
namespace Q1.Progress.Extra.Local
open Checkpoint

variable {a : Input} {u : Run a} {n : Nat}

def Load (u : Run a) : Work → Prop
  | .pack s => ReserveReads u s
  | .send d s => Response u (.submit d s) AnyTime (sendValue u d s)
  | .apply .. | .deliver .. => True
  | .issue d s => ColumnReads u d s
  | .exit d => FlagReads u d
  | .consume d r => Response u (.receive d r) AnyTime (recvValue u d r)
  | .forward d r | .retire d r | .post d r => OwnerReads u d r

structure Samples (u : Run a) : Prop where
  scalar : Ordinary u
  flags : ∀ d, FlagReads u d
  columns : ∀ d s, ColumnReads u d s

theorem Samples.needs (read : Samples u) (k) : Load u k := by
  cases k with
  | pack s => exact read.scalar.reserve s
  | send d s => exact read.scalar.send d s
  | apply | deliver => trivial
  | issue d s => exact read.columns d s
  | exit d => exact read.flags d
  | consume d r => exact read.scalar.consume d r
  | forward d r | retire d r | post d r => exact read.scalar.owner d r

theorem off (flat : Plateau u n) (k) (scheduled : u.Schedules k) (read : Load u k) :
    ¬ Ready a (u.cut n) k := by
  cases k with
  | pack s => exact Admit.noPack flat read scheduled
  | send d s => exact flat.noSend d s scheduled read
  | apply d s => exact (flat.noTransport d s).2 scheduled
  | deliver d s => exact (flat.noTransport d s).1 scheduled
  | issue d s => exact flat.blockIssue scheduled read
  | exit d => exact flat.blockExit scheduled read
  | consume d r => exact flat.noConsume d r scheduled read
  | post d r => exact (Poll.orbit flat d r scheduled read).posted
  | retire d r => exact fun en => (Poll.orbit flat d r scheduled read).endReader en.1 en.2
  | forward d r =>
    rintro ⟨room,s,gap⟩
    exact (Poll.orbit flat d r scheduled read).caught room s gap

theorem progress (k i) (scheduled : u.Schedules k) (read : Load u k)
    (enabled : Ready a (u.cut i) k) : ∃ j, i ≤ j ∧ u.cut i ≠ u.cut j := by
  apply Classical.byContradiction
  intro no
  have flat : Plateau u i := ⟨fun j hj => Eq.symm
    (Classical.byContradiction fun ne => no ⟨j,hj,ne⟩)⟩
  exact off flat k scheduled read enabled

structure Fair (u : Run a) : Prop where
  workers : u.Workers
  loads : Samples u
  transport : u.FairKind .transport
  copies : u.FairKind .copy

theorem Fair.schedules (h : Fair u) (k) : u.Schedules k := by
  intro site _
  cases kind : site.kind with
  | instruction => exact h.workers.scheduled site kind
  | transport => exact h.transport site kind
  | copy => exact h.copies site kind

theorem Fair.service (h : Fair u) : Service a u.cut :=
  fun k i active => progress k i (h.schedules k) (h.loads.needs k) (active i (Nat.le_refl _))

theorem Fair.completes (h : Fair u) : Eventually (fun j => Complete a (u.cut j)) :=
  eventuallyComplete u.valid u.mono h.service

/-- The original per-run fairness follows *after* the progress proof.
In particular, stable eventual visibility is never used to establish
the recurrence of a good checkpoint in the argument above. -/
theorem Fair.original (h : Fair u) : u.Fair := by
  refine ⟨h.workers.scheduled,?_,h.transport,h.copies⟩
  intro w l _
  obtain ⟨n,done⟩ := h.completes
  refine ⟨n,fun i hi ask => ?_⟩
  rw [noRead (u.sound i) (done i hi)] at ask
  contradiction

theorem latest (v : u.Visible) : Samples u :=
  ⟨ordinaryOfLatest v,fun d => (fromLatest _ d v).1,fun d => (fromLatest _ d v).2⟩

theorem iff_fair : Fair u ↔ u.Fair :=
  ⟨Fair.original,fun f => ⟨Run.workers_iff.mpr f.scheduled,latest f.visible,f.delivery,f.copies⟩⟩

open Fifo

theorem pair {b : Launch} (v : Pair.Trace b) (initial : v.state 0 = Pair.initial b)
    (readers : ∀ c, Fair (v.channel c)) :
    ∃ j, v.Finished j ∧ ∀ c d s,
      history (submitted (v.channel c) d s) j = history (landed (v.channel c) d s) j ∧
      history (issued (v.channel c) d s) j = history (applied (v.channel c) d s) j ∧
      ∀ t, t+4 < (b.slice c).total d s → Payment v c d s j t :=
  finish v initial fun c => Intermittent.iff_fair.mpr (readers c).original

theorem launch (b : Launch) :
    let v := Pair.client b
    (∀ c, Fair (v.channel c)) ∧ ∃ j, v.Finished j ∧ ∀ c d s t,
      t+4 < (b.slice c).total d s → Payment v c d s j t := by
  have h c := iff_fair.mpr ((Pair.runLaunch b).1 c)
  obtain ⟨j,done,more⟩ := pair _ rfl h
  exact ⟨h,j,done,fun c d s => (more c d s).2.2⟩

#assert_proof_axioms progress
#assert_proof_axioms Fair.service
#assert_proof_axioms Fair.completes
#assert_proof_axioms iff_fair
#assert_proof_axioms pair
#assert_proof_axioms launch
end Q1.Progress.Extra.Local
