import EVPayload
import EVPortBirth

/-! Actual release versus per-row publish. On one receiver, the
order of the acquired counts is exactly the order of their strict
release versions. The port may cover more than one row. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 36500000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

open WireLog (cutAt stepView)
open Q1.Progress.Evening (Birth)

structure Version (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x : Visit v d m) (tick : Nat) :
    Prop extends PortBirth z p H Y x (receiptEnd x) tick where
  read : (stepView v x.clock.read).read B 0 = some (.nvlTail d x.row.r,receiptEnd x)
  actual : (v.channel x.row.item.point.channel).event d x.row.r tick =
    some (.publishNvl (receiptEnd x))
  origin : Birth (v.channel x.row.item.point.channel) x.clock.read
    (.nvlTail d x.row.r) 0 (tick+1)
  atTick : (((cutAt v (tick+1)).counters x.row.item.point.channel).port d x.row.r).tail =
    receiptEnd x
  threshold : ∀ k, receiptEnd x ≤
    (((cutAt v k).counters x.row.item.point.channel).port d x.row.r).tail ↔ tick < k

variable {x y : Visit v d m} {a b : Nat}

theorem version (g : Resolved z p H Y) (x : Visit v d m) :
    ∃ tick, Version z p H Y x tick ∧
      ∀ stop t, PortBirth z p H Y x stop t → stop = receiptEnd x ∧ t = tick := by
  have view0 := g.copied d x
  obtain ⟨stop,t,record⟩ := visitPortBirth view0.row.life
  obtain ⟨read,_,_,_,_,j,_,_,_,actual,atTick,threshold,birth,_⟩ := view0.acquire
  have time := Nat.succ.inj (record.uniqueBirth _ birth)
  have amount : stop = receiptEnd x := record.stopAtFinish
  subst stop t
  exact ⟨j,⟨record,read,actual,birth,atTick,threshold⟩,
    fun _ _ alt => ⟨alt.stopAtFinish,(Nat.succ.inj (alt.uniqueBirth _ birth)).symm⟩⟩

theorem versionOrder (one : Version z p H Y x a) (two : Version z p H Y y b)
    (own : EveningC.Owner x.row y.row) :
    receiptEnd x ≤ receiptEnd y ↔ a ≤ b := by
  have cut := one.threshold (b+1)
  rw [own.1,own.2,two.atTick] at cut
  exact cut.trans Nat.lt_succ_iff

theorem sameVersion (one : Version z p H Y x a) (two : Version z p H Y y b)
    (own : EveningC.Owner x.row y.row) :
    receiptEnd x = receiptEnd y ↔ a = b := by
  have right := versionOrder one two own
  have left := versionOrder two one ⟨own.1.symm,own.2.symm⟩
  exact ⟨fun eq => Nat.le_antisymm (right.mp (Nat.le_of_eq eq)) (left.mp (Nat.le_of_eq eq.symm)),
    fun eq => Nat.le_antisymm (right.mpr (Nat.le_of_eq eq)) (left.mpr (Nat.le_of_eq eq.symm))⟩

theorem overlapVersion (one : Version z p H Y x a) (two : Version z p H Y y b)
    (own : EveningC.Owner x.row y.row)
    (left : ReceiverDue (cutAt v k) x.row.item.point.channel d x.row.r x.row.item.point.index)
    (right : ReceiverDue (cutAt v k) y.row.item.point.channel d y.row.r y.row.item.point.index) :
    a = b ∧ x.clock.read = y.clock.read ∧ x.clock.finish = y.clock.finish ∧
      receiptEnd x = receiptEnd y := by
  have all := sharedReceiver x y own left right
  exact ⟨(sameVersion one two own).mp all.2.2,all⟩

/-- Raw forward and receiver duties are at the proved visit clocks;
the earlier word's release version is fixed before the copy is read. -/
structure Inspected (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x : Visit v d m) : Prop extends Carried z p H Y x where
  release : ∃ tick, Version z p H Y x tick ∧
    ∀ stop t, PortBirth z p H Y x stop t → stop = receiptEnd x ∧ t = tick
  outbound : ∀ k j, Outgoing x k j ↔
    x.clock.copy < k ∧ k ≤ x.clock.wait ∧ j = x.clock.wait
  inbound : ∀ k j, Incoming x k j ↔
    x.clock.read < k ∧ k ≤ x.clock.finish ∧ j = x.clock.finish

theorem inspect (g : Resolved z p H Y) (x : Visit v d m) : Inspected z p H Y x :=
  ⟨carried x g,version g x,outgoing_iff x (g.timing.copy _),incoming_iff x (g.timing.copy _)⟩

#assert_proof_axioms version
#assert_proof_axioms versionOrder
#assert_proof_axioms sameVersion
#assert_proof_axioms overlapVersion
#assert_proof_axioms inspect
#print axioms inspect
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
