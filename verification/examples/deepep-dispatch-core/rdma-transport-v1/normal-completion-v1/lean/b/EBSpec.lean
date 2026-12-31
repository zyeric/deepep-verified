import O1Fields
import O1Channel
import AHReads

/-! Same-run interface. The successful schedule and cut are inputs to
the construction, not outputs of a new execution search. The per-domain
input contains no preselected merge schedule, tape or graph. -/
namespace Q1.Progress.Output.Evening
open CommVerify.DeepEP.Normal
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

structure Payload (B : Launch) (d : D) where
  src : Chain.Source
  lo : R → Nat
  experts : R → Nat
  pad : D → D → Nat → Chain.Row
  legal : ∀ s t, t < B.length s → Nvl.Pack.Legal false (src s t)
  mask : ∀ s t, t < B.length s → Nvl.Pack.mask (src s t) = (B.mask s d t).val

/-- Sufficient arithmetic bound for the source-rank prefix and instruction slice. -/
def Fits (B : Launch) (d : D) := ∀ r, (keys B d r).length * 96 < 2^32

variable {a : Input} {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}

/-- The endpoint of an NVL acquire must have been published. A cached
credit can name an older returned head. Idle words are current by definition. -/
structure QueueReads (u : Run a) (d : D) (n : Nat) : Prop where
  tail : ∀ r i, i < n → ∃ j, j ≤ i ∧ posted u d r j = u.values i (.nvlTail d r) 0
  head : ∀ r i, i < n → ∃ j, j ≤ i ∧ ((u.state j).endp d r).window.head =
      u.values i (.nvlHead d r) 0

structure Reads (v : Pair.Trace B) (n : Nat) (d : D) : Prop where
  control : ∀ c, CreditBridge.Lift.Reads (v.channel c) d n
  backed : ∀ c, Native.Backed (v.channel c) n
  queue : ∀ c, QueueReads (v.channel c) d n

def Fresh (v : Pair.Trace B) (n : Nat) :=
  ∀ c i, i < n → (v.channel c).values i = current ((v.channel c).cut i)

theorem currentQueue {u : Run a} (now : ∀ i, i < n → u.values i = current (u.cut i))
    (d : D) : QueueReads u d n := by
  constructor
  · intro r i hi
    refine ⟨i,Nat.le_refl _,?_⟩
    rw [now i hi]
    exact ((u.sound i).endp d r).equal.symm
  · intro r i hi
    exact ⟨i,Nat.le_refl _,by rw [now i hi]; rfl⟩

theorem fromFresh (cold : v.state 0 = Pair.initial B) (now : Fresh v n)
    (d : D) : Reads v n d := by
  refine ⟨fun c => CreditBridge.Lift.latest _ _ (congrFun cold c) (now c),?_,
    fun c => currentQueue (now c) d⟩
  intro c i hi e s t _
  refine ⟨i,Nat.le_refl _,?_⟩
  change _ = (v.channel c).values i (.credit e s) (N9.CoordinatorWindow.Projected.activeLane e)
  rw [now c i hi]
  rfl

/-- A logical clock whose marks are original copy and wait instructions.
All byte times on a hit are anchored at the native copy instruction.
The last field identifies the *actual* receive interval. -/
def Anchored (v : Pair.Trace B) (n : Nat) (d : D) (p : Safe.Plan) (c : D)
    (t : (p.chan c).Clock) :=
  ∀ r (j : (p.q c r).I),
    let x := (p.chan c).selectedAt r j
    ∃ e k, Actual v d r n e ∧ Bridge.Matches B d e p r ⟨c,j⟩ ∧
      Line v d r n e k ∧ ((p.chan c).stamp r j).inspect = k.inspect ∧
      (∀ b, t.serve r x.1 x.2 b = k.copy) ∧ t.last r j = k.copy ∧
      t.done r j = k.wait ∧ k.wait < (p.chan c).paid r j ∧
      (p.q c r).batch j = taken (v.channel c) d r (k.finish+1)

/-- Export for a fixed pair and domain. All fields are produced by the
constructor below the interface. No external Valid or Joint is requested. -/
structure Projection (v : Pair.Trace B) (n : Nat) (d : D) (data : Payload B d) where
  plan : Safe.Plan
  src : plan.src = data.src
  lo : plan.lo = data.lo
  experts : plan.experts = data.experts
  pad : plan.pad = data.pad
  aligned : ∀ r, Bridge.Aligned v n d plan r
  packet : ∀ c s (i : (plan.chan c).T s),
    ∃ y : Port.Packet v c d s n i.val, (plan.chan c).tx s i = y.tx ∧
      ∀ r, (plan.chan c).rx r s i = y.rx r
  tape : D → S → Chain.Channel.Tape
  accepted : ∀ c s, (plan.chan c).accepted s (tape c s) (Port.grants v c d s n)
  clock : ∀ c, (plan.chan c).Clock
  timed : ∀ c r, (clock c).Timed c r
  anchored : ∀ c, Anchored v n d plan c (clock c)

#assert_proof_axioms currentQueue
#assert_proof_axioms fromFresh
#print axioms fromFresh
end Q1.Progress.Output.Evening
