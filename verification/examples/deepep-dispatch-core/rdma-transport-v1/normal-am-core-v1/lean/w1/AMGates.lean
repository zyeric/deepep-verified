import AMPairs
import AMFlexible

/-! Exact clocks for the actual named pair. The logical packet write
occurs at pack, the provider landing write at land. The logical deposit
is observed on its own clock, the provider put at copy. The terminal
host sample is distinguished from the earlier logical snapshot. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F)
open Direct (Stage)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Posting Event Issue active byCut)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
    (a : Visit v d n)

def Visit.readTick : Stage → Nat
  | .rdma _ => a.clock.copy
  | _ => a.clock.finish

def Visit.writeTick (tick : Issue v → Nat) : Stage → Nat
  | .rdma _ => a.clock.pack
  | .slot _ => tick a.issue
  | .tile _ | .output _ => a.clock.finish

def Visit.deviceTick : Stage → Nat
  | .rdma _ => a.clock.land
  | .slot _ => a.clock.copy
  | .tile _ | .output _ => a.clock.finish

def Visit.sourceTick : Stage → Nat
  | .rdma _ => a.clock.copy
  | .slot _ | .tile _ => a.clock.finish
  | .output _ => n - 1

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (tick : Issue v → Nat)
local notation "alt" => raw u.bytes cold p tick

theorem logicalClock (t : Stage) :
    stamp alt (a.readAt p t) = a.readTick t ∧
    stamp alt (a.writeAt p t) = a.writeTick tick t := by
  cases t with
  | rdma f =>
    have time : (alt).time (a.writeAt p (.rdma f)) = (2*a.clock.pack,1) :=
      packTime a p u cold f
    unfold stamp
    rw [time]
    change 2*a.issue.start / 2 = a.clock.copy ∧ 2*a.clock.pack / 2 = a.clock.pack
    rw [a.started]
    omega
  | slot op =>
    change 2*a.clock.finish / 2 = a.clock.finish ∧ 2*tick a.issue / 2 = tick a.issue
    omega
  | tile w | output w =>
    change 2*a.clock.finish / 2 = a.clock.finish ∧ 2*a.clock.finish / 2 = a.clock.finish
    omega

theorem logicalGates (t : Stage) (k : Nat) :
    (byCut alt k (a.readAt p t) ↔ a.readTick t < k) ∧
    (byCut alt k (a.writeAt p t) ↔ a.writeTick tick t < k) := by
  have r : (alt).access (a.readAt p t) = .read := by
    cases t with
    | rdma f => exact _root_.W2.Stream.loadActive u.bytes cold p a.issue f
    | _ => rfl
  have w : (alt).access (a.writeAt p t) = .write := by
    have supply := (_root_.W2.Stream.spans u.bytes cold p).spans (a.readAt p t) r
    cases t <;> exact supply.writer
  have ra : active alt (a.readAt p t) := by unfold active; rw [r]; decide
  have wa : active alt (a.writeAt p t) := by unfold active; rw [w]; decide
  obtain ⟨x,y⟩ := logicalClock a u cold p tick t
  rw [inside ra,inside wa,x,y]
  exact ⟨Iff.rfl,Iff.rfl⟩

variable {u} {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} (z : Supplied u fit h done)
local notation "live" => W2.Full.prefixAt z

def HostSource := ∀ d, ∀ x : Direct.Row v d n, ∀ f : F,
  (z.source.m d).read x (.output f) = DHost.sample (z.observers.host d) x f

theorem canonicalHost (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (provider : Q1.Progress.Evening.Provider v n) (finish : v.Finished n) :
    HostSource (W2.Rise.model u fit provider finish) := by
  intro d x f
  rfl

theorem deviceGates (main : Endpoint z) (host : HostSource z) (t : Stage) (k : Nat) :
    (live k ((z.source.m d).read a.row t) ↔ a.sourceTick t < k) ∧
    (live k ((z.source.m d).writer a.row t) ↔ a.deviceTick t < k) := by
  have fam := main.data.timing.family
  have named (op : W2.Full.Op) :
      live k (op.event z.source a.row) ↔ op.tick a.clock < k :=
    fam.exactAt _ _ (.inr ⟨d,a.row,a.clock,a.line,op,rfl,rfl⟩) k
  cases t with
  | rdma f => exact ⟨named (.load f),named (.landing f)⟩
  | slot op => exact ⟨named (.slot op),named (.put op)⟩
  | tile w => exact ⟨named (.tile w),named (.store w)⟩
  | output f =>
    constructor
    · rw [host]
      have test := (main.schedule k).2.2 d a.row.r (a.row.item.row B d a.row.r) f
      have gate := test.trans (main.schedule k).1
      have pos := a.line.ended
      apply gate.trans
      change n ≤ k ↔ n - 1 < k
      omega
    exact fam.exactAt _ _ (.inl (W2PO.Sparse.Window.allRows z d a.row a.line f).2) k

theorem bothLive (main : Endpoint z) (host : HostSource z) (t : Stage) (k : Nat) :
    live k ((z.source.m d).read a.row t) ↔
      byCut (raw u.bytes h.cold p tick) k (a.readAt p t) ∧
        (∀ f, t = .output f → n ≤ k) := by
  rw [(deviceGates a z main host t k).1,(logicalGates a u h.cold p tick t k).1]
  cases t with
  | output f =>
    have pos := a.line.ended
    simp only [Visit.sourceTick,Visit.readTick,Direct.Stage.output.injEq]
    exact ⟨fun lt => ⟨by omega,fun _ _ => by omega⟩,fun h => by
      have := h.2 f rfl
      omega⟩
  | _ => simp [Visit.sourceTick,Visit.readTick]

#assert_proof_axioms logicalClock
#assert_proof_axioms logicalGates
#assert_proof_axioms canonicalHost
#assert_proof_axioms deviceGates
#assert_proof_axioms bothLive
#print axioms bothLive
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
