import AHCompleteReceipt
import F2Rows

/-! The forwarder model uses a block-zero owner after normalizing the
logical reader. The paired state is indexed by channel outside that
owner. Keep this index when relating the report to an F2 key. This
proves a logical injection only, not source or physical address equality. -/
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

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Address
open N9.ForwarderBatch (ReportAddress)
open ForwardCredit (Key Rows position)
variable {c' d' : D} {s' : S} {r' : R} {a' : Input}

def localReport (a : Input) (d : D) (s : S) (r : R) :=
  (a.cfg d r).owner.report s

def label (c : D) (addr : ReportAddress) : ReportAddress :=
  {addr with block := 2*c.val}

theorem rank (a : Input) (c d s : D) (r : R) :
    (a.cfg d r).owner.rank = (spec a c d s).key.rank := by
  apply Fin.ext
  change d.val*8 = 8*d.val + 0
  omega

theorem normalized (a : Input) (c d s : D) (r : R) :
    label c (localReport a d s r) = (spec a c d s).key.report r := by
  unfold localReport label N9.ForwarderBatch.Owner.report
  simp only [rank a c d s r,Input.logical]
  rfl

theorem direct (a : Input) (c d s : D) (r : R) :
    localReport a d s r = (spec a c d s).key.report r ↔ c = 0 := by
  constructor
  · intro eq
    have k := congrArg ReportAddress.block eq
    change 0 = 2*c.val at k
    apply Fin.ext
    change c.val = 0
    omega
  rintro rfl
  exact normalized a 0 d s r

theorem rawCollision (a a' : Input) (d s : D) (r : R) :
    localReport a d s r = localReport a' d s r ∧
    (spec a 0 d s).key.report r ≠ (spec a' 1 d s).key.report r := by
  refine ⟨rfl,?_⟩
  intro eq
  exact (by decide : (0 : D) ≠ 1) (Key.separate eq).2.2.1

theorem separate (eq : label c (localReport a d s r) = label c' (localReport a' d' s' r')) :
    c = c' ∧ d = d' ∧ s = s' ∧ r = r' := by
  rw [normalized,normalized] at eq
  obtain ⟨domain,_,channel,source,reader⟩ := Key.separate eq
  exact ⟨channel,domain,source,reader⟩

theorem recognizer (a : Input) (c d s : D) : Rows (spec a c d s) ↔ c = 0 := by
  refine ⟨fun h => h.channel,?_⟩
  rintro rfl
  refine ⟨valid a 0 d s,rfl,rank a 0 d s,a.logical d,fun _ => rfl,?_⟩
  intro record mem
  change record ∈ a.records d s at mem
  obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
  rw [←eq]; rfl

theorem identity (eq : position (spec a c d s) j = position (spec a' c' d' s') q) :
    c = c' ∧ d = d' ∧ s = s' ∧ j = q := by
  have keys := (Prod.mk.inj eq).1
  have chan : c = c' := congrArg Key.channel keys
  have dom : d = d' := congrArg Key.domain keys
  have src : s = s' := congrArg Key.source keys
  subst c' d' s'
  exact ⟨rfl,rfl,rfl,ForwardCredit.ticketIdentity (g := spec a c d s) eq⟩

theorem layoutKey (l : Launch) (c d s : D) (r : R) :
    Layout.address l c d (Layout.forwarder c r) s =
      (spec (l.slice c) c d s).key.report r := by
  unfold Layout.address
  rw [(Layout.rotation c r).1]
  exact normalized _ _ _ _ _

theorem sameReport (l : Launch) (eq :
    Layout.address l c d (Layout.forwarder c r) s =
      (spec (l.slice c') c' d' s').key.report r') :
    c = c' ∧ d = d' ∧ s = s' ∧ r = r' := by
  rw [layoutKey] at eq
  obtain ⟨domain,_,channel,source,reader⟩ := Key.separate eq
  exact ⟨channel,domain,source,reader⟩

#assert_proof_axioms layoutKey
#assert_proof_axioms sameReport
#assert_proof_axioms normalized
#assert_proof_axioms rawCollision
#assert_proof_axioms separate
#assert_proof_axioms recognizer
#assert_proof_axioms identity
end Address
end Q1.Progress.CreditBridge.Lift
