import AMInventory

/-! A metadata-only read still sees an actual received word. We recover
the landing writer, even in the device cut at inspection. The visit
witnessing this writer need not belong to the inspector. In particular
we do not identify an earlier inspection with its later copy. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Consistent Execution)
open EveningC (Read)
open EveningC.SerialCut (program)
open EveningC.Reuse (Access represented)
open _root_.W2.Stream (Posting Event Issue byCut pack)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d c : D} {r : R} {s : S} {j i : Nat}
    {p : Posting v} {e : Event p}

def checkMask (p : Posting v) (d c : D) (s : S) (r : R) (j i : Nat) : Event p :=
  .inl (d,.get c s r j .metadata i .mask)

theorem checkExists (cold : v.state 0 = Pair.initial B) (p : Posting v) (x : Issue v) :
    ∃ i, i < x.start ∧ Inspects (checkMask p x.d x.item.point.channel x.item.source x.r
      x.item.ticket i) := by
  obtain ⟨b,lt,_,ev⟩ := x.action.inspect (Native.coldChannel v cold _)
  exact ⟨b,lt,_,_,_,_,_,_,.inspect ev,rfl⟩

theorem checkTime (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (tick : Issue v → Nat) (act : Access (v.channel c) d s r j .metadata i) (k : Nat) :
    byCut (raw u.bytes cold p tick) k (checkMask p d c s r j i) ↔ i < k := by
  have rd := (inspections (n := 0) cold p u (checkMask p d c s r j i)
    ⟨d,c,s,r,j,i,act,rfl⟩).1
  have a : _root_.W2.Stream.active (raw u.bytes cold p tick) (checkMask p d c s r j i) :=
    fun bad => by have clash := rd.symm.trans bad; contradiction
  exact ⟨fun hit => Nat.lt_of_mul_lt_mul_left hit.2,
    fun lt => ⟨a,Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)⟩⟩

theorem checkedStore (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (p : Posting v) (act : Access (v.channel c) d s r j .metadata i) :
    ∃ a : Visit v d n, a.clock.land < i ∧
      a.writeAt p (.rdma .mask) = .inl (d,.put c s j .mask) := by
  obtain ⟨_,_,res,_⟩ := act.reservation cold (by decide) (Nat.lt_succ_self i)
  obtain ⟨x,ch,src,num⟩ := represented cold done.complete res.member res.ticket
  obtain ⟨t,l⟩ := line cold x.actual
  have atI := act.arrived (Native.coldChannel v cold _) (by decide)
  have crossed := l.wire.delivery
  rw [ch,src,num] at crossed
  have before := crosses (fun _ _ le => (((v.channel c).grows le).link d s).published) crossed atI
  refine ⟨⟨x,t,l⟩,before,?_⟩
  change Sum.inl (d,EveningC.Reuse.Projection.Op.put x.item.point.channel x.item.source x.item.ticket .mask) = _
  rw [ch,src,num]

variable {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "rawS" => raw u.bytes h.cold p
local notation "base" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "orig" => ordered (program base) R
local notation "seen" => W2.Full.prefixAt z

def Inspected (z : Supplied u fit h done) (p : Posting v)
    (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) (e : Event p) :=
  ∃ d, ∃ a : Visit v d n,
    let t := Direct.Stage.rdma .mask
    let w := (z.source.m d).writer a.row t
    Read (ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R) X e (a.writeAt p t)
      (a.word u t) ∧
    z.source.g.p.access w = .write ∧
    z.source.g.p.address w = (a.name t).provider z.source ∧
    z.source.g.p.writeValue w = X.readValue e ∧
    (∀ tick k, byCut (raw u.bytes h.cold p tick) k e → W2.Full.prefixAt z k w) ∧
    ∀ b : Port v n, b.rd p ≠ e

theorem inspect (main : Endpoint z) (host : HostSource z)
    (run : LocalRun u h.cold R X) (hit : Inspects e) : Inspected z p R X e := by
  obtain ⟨rd,apart⟩ := inspections (n := n) h.cold p u e hit
  obtain ⟨d,c,s,r,j,i,act,rfl⟩ := hit
  obtain ⟨a,lt,name⟩ := checkedStore h.cold done p act
  let t := Direct.Stage.rdma .mask
  have prior := readLogical u h.cold a t run
  have onDevice := readDevice a t z.source
  have rx := run.reads (checkMask p d c s r j i) rd
  have word : (base).value (.inl (d,.put c s j .mask)) = a.word u t := by
    rw [← name]
    exact prior.stored
  change Read orig X (checkMask p d c s r j i) (.inl (d,.put c s j .mask))
    ((base).value (.inl (d,.put c s j .mask))) at rx
  rw [word,← name] at rx
  refine ⟨d,a,rx,onDevice.write,a.plane z.source t,onDevice.stored.trans rx.loaded.symm,?_,apart⟩
  intro tick k live
  exact (deviceGates a z main host t k).2.mpr
    (Nat.lt_trans lt ((checkTime u h.cold tick act k).mp live))

#assert_proof_axioms checkExists
#assert_proof_axioms checkTime
#assert_proof_axioms checkedStore
#assert_proof_axioms inspect
#print axioms inspect
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
