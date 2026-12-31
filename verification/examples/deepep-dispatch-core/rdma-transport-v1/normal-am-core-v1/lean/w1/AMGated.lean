import AMInspect
import AMFieldCalendar

/-! All access pairs, including the private buffer. Consumer observation
is immediate for ordinary reads. Only the host sample needs the first
completion gate. Landing and deposit have separate write clocks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel.Port
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Posting Event Issue byCut)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} (z : Supplied u fit h done) (p : Posting v)
    (tick : Issue v → Nat) (a b : Port v n)

def ready (k : Nat) := ∀ f, a.layer = .data (.output f) → n ≤ k

def readTick := match a.layer with
  | .data t => a.visit.readTick t
  | .work _ => a.visit.clock.copy

def writeTick := match a.layer with
  | .data t => a.visit.writeTick tick t
  | .work _ => a.visit.clock.copy

def storeTick := match a.layer with
  | .data t => a.visit.deviceTick t
  | .work _ => a.visit.clock.copy

local notation "orig" => byCut (raw u.bytes h.cold p tick)
local notation "live" => W2.Full.prefixAt z

structure Gates (k : Nat) : Prop where
  readAt : orig k (a.rd p) ↔ a.readTick < k
  writeAt : orig k (a.wr p) ↔ a.writeTick tick < k
  device : live k (a.write z.source) ↔ a.storeTick < k
  sample : live k (a.read z.source) ↔ orig k (a.rd p) ∧ a.ready k

theorem gates (main : Endpoint z) (host : HostSource z) (k : Nat) : Gates z p tick a k := by
  obtain ⟨d,x,t|f⟩ := a
  · obtain ⟨r,w⟩ := logicalGates x u h.cold p tick t k
    have pair := bothLive x p tick z main host t k
    refine ⟨r,w,(deviceGates x z main host t k).2,?_⟩
    exact pair.trans (and_congr_right fun _ =>
      ⟨fun h0 f eq => h0 f (Layer.data.inj eq),fun w0 f eq => w0 f (congrArg Layer.data eq)⟩)
  have rd : orig k (_root_.W2.Stream.pull p x.issue f) ↔ x.clock.copy < k := by
    rw [← x.started]
    exact ⟨fun live0 => Nat.lt_of_mul_lt_mul_left live0.2,
      fun lt => ⟨by intro bad; contradiction,Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)⟩⟩
  have wr : orig k (_root_.W2.Stream.fill p x.issue f) ↔ x.clock.copy < k := by
    rw [← x.started]
    exact ⟨fun live0 => Nat.lt_of_mul_lt_mul_left live0.2,
      fun lt => ⟨by intro bad; contradiction,Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)⟩⟩
  have named (op : W2.Full.Op) :
      live k (op.event z.source x.row) ↔ op.tick x.clock < k :=
    main.data.timing.family.exactAt _ _ (.inr ⟨d,x.row,x.clock,x.line,op,rfl,rfl⟩) k
  refine ⟨rd,wr,named (.fill f),?_⟩
  exact (named (.pull f)).trans
    ⟨fun lt => ⟨rd.mpr lt,by intro _ eq; cases eq⟩,fun hit => rd.mp hit.1⟩

variable {p} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}

local notation "prog" => ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def Correspond (k : Nat) (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) :=
  Located (maskP (ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R) (orig k))
    (maskX X (orig k)) (a.rd p) (a.wr p) (b.rd p) (b.wr p)
    (a.word u) (b.word u) a.gen b.gen (a.name = b.name) ∧
  Located (maskP z.source.g.p (live k)) (maskX z.source.g.x (live k))
    (a.read z.source) (a.write z.source) (b.read z.source) (b.write z.source)
    (a.word u) (b.word u) a.gen b.gen (a.name = b.name)

theorem correspond_iff (main : Endpoint z) (host : HostSource z)
    (full : Compare a b h.cold z.source R X)
    (valid : Consistent (maskP prog (orig k)) (maskX X (orig k))) :
    Correspond z tick a b k R X ↔ live k (a.read z.source) ∧ live k (b.read z.source) := by
  refine ⟨fun pair => ⟨(_root_.W2.Mask.rd.mp pair.2.first.read).1,
    (_root_.W2.Mask.rd.mp pair.2.second.read).1⟩,?_⟩
  rintro ⟨l,r⟩
  exact pairedCuts a b full valid (main.data.timing.family.check k)
    (((gates z p tick a main host k).sample).mp l).1
    (((gates z p tick b main host k).sample).mp r).1 l r

theorem together (main : Endpoint z) (host : HostSource z) (sep : Separates z.source)
    (g : FieldOrder.Builds u h.cold p R) (ok : Consistent prog X)
    (onTime : ∀ e : _root_.W2.Stream.Ended v, e.last < k → tick e.issue < k) :
    Correspond z tick a b k R X ↔
      (a.readTick < k ∧ a.ready k) ∧ (b.readTick < k ∧ b.ready k) := by
  have v0 := ((FieldOrder.rawSlice_iff u h.cold p tick g ok k).mpr onTime).valid
  have l := gates z p tick a main host k
  have r := gates z p tick b main host k
  rw [correspond_iff z tick a b main host (fieldProject a b g ok sep) v0,l.sample,r.sample,
    l.readAt,r.readAt]

#assert_proof_axioms gates
#assert_proof_axioms correspond_iff
#assert_proof_axioms together
#print axioms together
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel.Port
