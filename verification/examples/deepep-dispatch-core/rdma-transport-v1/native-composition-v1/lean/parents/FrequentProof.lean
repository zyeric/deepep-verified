import UsefulAttempts
import UseProgress

/-! From single-instruction recurrence to useful local progress, even if
other instructions get arbitrary samples. The global client recovers the
original replay, event chronology, and the exact list of endpoints. -/
namespace Q1.Progress.Extra

variable {a : Input} {u : Run a} {n : Nat}

def Needs (u : Run a) : Work → Prop
  | .pack s => ∀ t, Response u (.start s t) AnyTime (ExactAt u)
  | .send d s => Response u (.submit d s) AnyTime (sendValue u d s)
  | .apply .. | .deliver .. => True
  | .issue d _ | .exit d =>
      ∀ b, Response u (.scan d) (fun i => (u.state i).scan d = b) (ExactAt u)
  | .consume d r => Response u (.receive d r) AnyTime (recvValue u d r)
  | .forward d r | .retire d r | .post d r =>
      ∀ f, Response u (.run d r) (fun i => u.owner d r i = f) (ExactAt u)

theorem Responsive.localLoads (read : Responsive u) (k) : Needs u k := by
  cases k with
  | pack s => exact read.reserve s
  | send d s => exact read.send d s
  | apply | deliver => trivial
  | issue d _ | exit d => exact read.scan d
  | consume d r => exact read.consume d r
  | forward d r | retire d r | post d r => exact read.owner d r

theorem Plateau.silent (flat : Plateau u n) (k) (supply : u.Schedules k) (read : Needs u k) :
    ¬ Ready a (u.cut n) k := by
  cases k with
  | pack s => exact flat.noPack s supply read
  | send d s => exact flat.noSend d s supply read
  | apply d s => exact (flat.noTransport d s).2 supply
  | deliver d s => exact (flat.noTransport d s).1 supply
  | issue d s => exact flat.noIssue d s supply read
  | exit d => exact flat.noExit d supply read
  | consume d r => exact flat.noConsume d r supply read
  | post d r => exact (flat.ownerOrbit d r supply read).posted
  | retire d r => exact fun en => (flat.ownerOrbit d r supply read).endReader en.1 en.2
  | forward d r =>
    rintro ⟨room,s,gap⟩
    exact (flat.ownerOrbit d r supply read).caught room s gap

/-- A single present guard suffices. Scheduling and load obligations are
restricted to the relevant group. This may be a different effective
counter from the one the waiting actor would like to change. -/
theorem change (k i) (schedule : u.Schedules k) (read : Needs u k)
    (ready : Ready a (u.cut i) k) : ∃ j, i ≤ j ∧ u.cut i ≠ u.cut j := by
  apply Classical.byContradiction
  intro no
  have flat : Plateau u i := ⟨fun j hj => Eq.symm
    (Classical.byContradiction fun ne => no ⟨j,hj,ne⟩)⟩
  exact flat.silent k schedule read ready

structure Intermittent (u : Run a) : Prop where
  workers : u.Workers
  samples : Responsive u
  transport : u.FairKind .transport
  copies : u.FairKind .copy

namespace Intermittent

theorem schedules (h : Intermittent u) (k) : u.Schedules k := by
  intro site _
  cases kind : site.kind with
  | instruction => exact h.workers.scheduled site kind
  | transport => exact h.transport site kind
  | copy => exact h.copies site kind

theorem service (h : Intermittent u) : Service a u.cut :=
  fun k i guard => change k i (h.schedules k) (h.samples.localLoads k) (guard i (Nat.le_refl _))

theorem completes (h : Intermittent u) : Eventually (fun i => Complete a (u.cut i)) :=
  eventuallyComplete u.valid u.mono h.service

/-- Conversion is a consequence of termination: eventual visibility is
then vacuous, since no actual control instruction performs another load. -/
theorem fair (h : Intermittent u) : u.Fair := by
  refine ⟨h.workers.scheduled,?_,h.transport,h.copies⟩
  intro w l _
  obtain ⟨n,done⟩ := h.completes
  refine ⟨n,fun i hi ask => ?_⟩
  rw [noRead (u.sound i) (done i hi)] at ask
  contradiction

theorem iff_fair : Intermittent u ↔ u.Fair :=
  ⟨fair,fun f => ⟨Run.workers_iff.mpr f.scheduled,responsive (weaker f.visible),f.delivery,f.copies⟩⟩

end Intermittent

open Fifo

theorem finish {b : Launch} (v : Pair.Trace b)
    (initial : v.state 0 = Pair.initial b) (supply : ∀ c, Intermittent (v.channel c)) :
    ∃ j, v.Finished j ∧ ∀ c d s,
      history (submitted (v.channel c) d s) j = history (landed (v.channel c) d s) j ∧
      history (issued (v.channel c) d s) j = history (applied (v.channel c) d s) j ∧
      ∀ t, t+4 < (b.slice c).total d s → Payment v c d s j t := by
  obtain ⟨j,done⟩ := v.actualFinish initial (fun c => (supply c).fair)
  refine ⟨j,done,fun c d s => ?_⟩
  obtain ⟨data,grant⟩ := exactHistory v initial done c d s
  exact ⟨data,grant,pastWindow v initial done c d s⟩

theorem byConstruction (b : Launch) :
    (∀ c, Intermittent ((Pair.client b).channel c)) ∧ ∃ n, (Pair.client b).Finished n := by
  have h c := Intermittent.iff_fair.mpr ((Pair.runLaunch b).1 c)
  obtain ⟨j,done,_⟩ := finish _ rfl h
  exact ⟨h,j,done⟩

#assert_proof_axioms change
#assert_proof_axioms Intermittent.service
#assert_proof_axioms Intermittent.completes
#assert_proof_axioms Intermittent.iff_fair
#assert_proof_axioms finish
#assert_proof_axioms byConstruction
end Q1.Progress.Extra
