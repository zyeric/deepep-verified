import EBQueue
import EBMark
import EBStreams
import EBSender

/-! The same sheets, queues, grants and report tapes are used for all
fields of the plan. None of the constructors below takes a target
Valid, a merge template, or a replacement run. -/
namespace Q1.Progress.Output.Evening
open CommVerify.DeepEP.Normal

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}

/-- The queue clauses constrain successful receive operations and real
head polls only. The scanner clauses name exactly the relevant source. -/
structure Provider (v : Pair.Trace B) (n : Nat) (d : D) : Prop where
  asks : ∀ c s i, i < n → Sender.Asked (v.channel c) d s i
  backed : ∀ c, Native.Backed (v.channel c) n
  sources : ∀ c, Receive.Sources (v.channel c) d n

theorem Reads.provider (reads : Reads v n d) : Provider v n d :=
  ⟨fun c s i hi => Sender.asked (reads.control c i hi) s,reads.backed,
    fun c => Receive.resolve (reads.queue c).tail (reads.queue c).head⟩

theorem freshTurns (schedule : All.UsesTurns v) : Fresh v n := by
  intro c i _
  rw [Run.values,schedule c,All.cycle_eq]
  split <;> exact World.latestValues _ _ _

namespace Build
variable (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
  (data : Payload B d) (small : Fits B d) (p : Provider v n d)

noncomputable def chan (c d : D) :=
  Port.channel (Port.sheet cold (Native.Joint.atEnd cold done) c d) (walk v n c d)

theorem matchRows (v : Pair.Trace B) (n : Nat) (c d s) :
    Sender.Matches v c d n (walk v n c d) s :=
  fun r => (Walk.reports (v.channel c) d r s n).symm

include p in
theorem accepts (c s) :
    (chan cold done c d).accepted s (Sender.tape (v.channel c) d s n)
      (Port.grants v c d s n) := by
  let w := Port.sheet cold (Native.Joint.atEnd cold done) c d
  have replay := (Sender.comparison w (walk v n c d) cold done s (p.asks c s) _).mpr
    ⟨rfl,Port.copied w (walk v n c d) cold (p.backed c) s⟩
  exact ⟨replay,fun r => (Sender.reports (v.channel c) d s r n).trans (matchRows v n c d s r)⟩

include small p in
theorem valid (c) : (chan cold done c d).Valid := by
  let w := Port.sheet cold (Native.Joint.atEnd cold done) c d
  exact ⟨by change 0 < 4;decide,by change 0 < 2;decide,
    fun r => walked cold done (p.sources c) (small r),Mark.batch w (walk v n c d),
    Port.forward w (walk v n c d),fun s => ⟨_,_,accepts cold done p c s⟩⟩

noncomputable def plan : Safe.Plan where
  n := B.length
  cut := B.cut
  src := data.src
  lo := data.lo
  experts := data.experts
  pad := data.pad
  chan c := chan cold done c d
  legal := data.legal
  streams := data.streams
  valid := valid cold done small p
  starts := Layout.adjacent B d

theorem aligned (r) : Bridge.Aligned v n d (plan cold done data small p) r :=
  ⟨cold,done.complete,⟨fun _ => rfl,fun _ _ _ => Iff.rfl,data.mask⟩,
    fun c => Walk.examined (congrFun cold c) (done.complete c) d r⟩

theorem packet (c s) (i : (chan cold done c d).T s) :
    ∃ y : Port.Packet v c d s n i.val, (chan cold done c d).tx s i = y.tx ∧
      ∀ r, (chan cold done c d).rx r s i = y.rx r := by
  let w := Port.sheet cold (Native.Joint.atEnd cold done) c d
  exact ⟨w s i,Port.outAt w (walk v n c d) i,Port.visitAt w (walk v n c d) i⟩

#assert_proof_axioms aligned
#assert_proof_axioms packet
#assert_proof_axioms accepts
#print axioms plan
#print axioms aligned
end Build
end Q1.Progress.Output.Evening
