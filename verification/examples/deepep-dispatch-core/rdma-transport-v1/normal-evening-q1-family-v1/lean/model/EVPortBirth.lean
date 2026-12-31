import AMJoinLife

/-! The raw NVL-tail publication is dated on the same trace as the
joined lifecycle. The joined publish and consume nodes are markers. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (Use)
open Q1.Progress.Evening (Birth Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {d : D}

structure PortBirth (z : Supplied u fit h done) (p : Posting v)
    (H : Join.Checks p → z.source.g.E) (Y : Execution (Join.Carrier z p) Nat)
    (x : Visit v d n) (stop tick : Nat) : Prop where
  release : Release v n d x.row.r x.row.item x.clock stop tick
  uniqueBirth : ∀ j,
    Birth (v.channel x.row.item.point.channel) x.clock.read (.nvlTail d x.row.r) 0 j →
      j = tick+1
  chosen : Native.Joint.Chosen v x.row.item.point.channel tick
  strictVersion : posted (v.channel x.row.item.point.channel) d x.row.r tick < stop
  sameTick : tick = x.clock.publish ↔
    posted (v.channel x.row.item.point.channel) d x.row.r (x.clock.publish+1) = stop
  clock : x.clock.copy < x.clock.wait ∧ x.clock.wait < x.clock.publish ∧
    x.clock.publish ≤ tick ∧ tick < x.clock.read ∧ x.clock.read < x.clock.finish ∧
    x.clock.finish < n
  stopAtFinish : stop = taken (v.channel x.row.item.point.channel) d x.row.r (x.clock.finish+1)
  window : taken (v.channel x.row.item.point.channel) d x.row.r x.clock.read ≤
      x.row.item.point.index ∧ x.row.item.point.index < stop ∧
    stop ≤ posted (v.channel x.row.item.point.channel) d x.row.r x.clock.read
  receiver : Start (v.channel x.row.item.point.channel) d x.row.r x.clock.read stop
  held : ∀ k, x.clock.read < k → k ≤ x.clock.finish →
    pending (v.channel x.row.item.point.channel) d x.row.r k = some stop ∧
      taken (v.channel x.row.item.point.channel) d x.row.r k =
        taken (v.channel x.row.item.point.channel) d x.row.r x.clock.read
  cleared : pending (v.channel x.row.item.point.channel) d x.row.r (x.clock.finish+1) = none
  order : ∀ a : Use, let N := Join.node z p x
    Y.cause (N .drain) (N .publish) ∧ Y.cause (N .publish) (N .consume) ∧
    Y.cause (N .consume) (N (.slot a)) ∧ Y.cause (N (.slot a)) (N .finish)
  cuts : ∀ k,
    (Join.Live z p k (Join.node z p x .publish) ↔ x.clock.publish < k) ∧
    (Join.Live z p k (Join.node z p x .consume) ↔ x.clock.read < k) ∧
    (Join.Live z p k (Join.node z p x .finish) ↔ x.clock.finish < k) ∧
    (Join.Live z p k (Join.node z p x .consume) → tick < k)

variable {z : Supplied u fit h done} {p : Posting v} {H : Join.Checks p → z.source.g.E}
    {Y : Execution (Join.Carrier z p) Nat} {x : Visit v d n} {stop tick : Nat}

local notation "portRun" => v.channel x.row.item.point.channel

theorem portBirthFromRelease (life : Join.Life z p H Y x)
    (rel : Release v n d x.row.r x.row.item x.clock stop tick) :
    PortBirth z p H Y x stop tick := by
  have earlier := rel.birth.first tick (Nat.lt_succ_self _)
  rw [rel.exactValue] at earlier
  have strict : posted portRun d x.row.r tick < stop :=
    calc
      posted portRun d x.row.r tick = (Word.nvlTail d x.row.r).value ((portRun).cut tick) :=
        (((portRun).sound tick).endp d x.row.r).equal.symm
      _ < stop := earlier
  have same : tick = x.clock.publish ↔
      posted portRun d x.row.r (x.clock.publish+1) = stop := by
    constructor
    · intro eq
      simpa only [eq] using rel.landed
    · intro own
      apply Nat.le_antisymm _ rel.bounds.1
      apply Nat.le_of_not_gt
      intro later
      have le := postedMono portRun d x.row.r (x.clock.publish+1) tick
        (Nat.succ_le_of_lt later)
      rw [own] at le
      exact Nat.not_lt_of_ge le strict
  have available : stop ≤ posted portRun d x.row.r x.clock.read :=
    calc
      stop = posted portRun d x.row.r (tick+1) := rel.landed.symm
      _ ≤ posted portRun d x.row.r x.clock.read :=
        postedMono portRun d x.row.r _ _ rel.birth.earlier
  have batch : stop = taken portRun d x.row.r (x.clock.finish+1) := by
    have value := x.line.path.receive.value
    rw [rel.exactValue, Nat.min_eq_left available] at value
    exact value.symm
  obtain ⟨_,copyWait,waitPublish,_,readFinish⟩ := x.line.path.order
  have rowWindow := x.line.path.interval
  refine ⟨rel,fun _ other => other.unique rel.birth,Native.Joint.eventChosen rel.event,
    strict,same,⟨copyWait,waitPublish,rel.bounds.1,rel.bounds.2.1,readFinish,x.line.ended⟩,
    batch,⟨rowWindow.1,?_,available⟩,?_,?_,x.line.path.cleared,?_,?_⟩
  · rw [batch]
    exact rowWindow.2.1
  · rw [batch]
    exact x.line.path.receive
  · intro k started active
    rw [batch]
    exact x.line.path.held k started active
  · intro a
    obtain ⟨_,_,_,_,_,_,_,drain,publish,consume,finish⟩ := life.route .mask a
    exact ⟨drain,publish,consume,finish⟩
  · intro k
    have publish := life.dates .publish k
    have consume := life.dates .consume k
    have finish := life.dates .finish k
    exact ⟨publish,consume,finish,fun live => Nat.lt_trans rel.bounds.2.1 (consume.mp live)⟩

theorem visitPortBirthThrough (life : Join.Life z p H Y x) :
    let dev := z.placed.view (rings u h done fit)
    ∃ j time, Through dev z.observers (z.source.m d) x.row j x.clock time
      (z.source.write d x.row) (z.source.read d x.row) ∧
      PortBirth z p H Y x (((dev.plan d).q j.1 x.row.r).stop j.2.val) time := by
  intro dev
  obtain ⟨j,w,time,walk⟩ := z.checked.1.through.each d x.row
  have same := walk.batch.line.unique x.line
  subst w
  exact ⟨j,time,walk,portBirthFromRelease life walk.batch⟩

theorem visitPortBirth (life : Join.Life z p H Y x) :
    ∃ stop tick, PortBirth z p H Y x stop tick := by
  obtain ⟨_,_,_,version⟩ := visitPortBirthThrough life
  exact ⟨_,_,version⟩

theorem PortBirth.beforeReuse (old : PortBirth z p H Y x stop tick)
    {s : S} {ticket index copy : Nat}
    (next : Copy portRun d x.row.r s ticket index copy)
    (later : x.row.item.point.index < index)
    (slot : x.row.item.point.index % 4 = index % 4) :
    x.clock.finish < copy ∧ x.row.item.point.index < ((portRun).owner d x.row.r copy).nvlHead ∧
      x.row.item.point.index / 4 < index / 4 :=
  old.release.line.path.reuse next later slot

#assert_proof_axioms portBirthFromRelease
#assert_proof_axioms visitPortBirthThrough
#assert_proof_axioms visitPortBirth
#assert_proof_axioms PortBirth.beforeReuse
#print axioms PortBirth.beforeReuse
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
