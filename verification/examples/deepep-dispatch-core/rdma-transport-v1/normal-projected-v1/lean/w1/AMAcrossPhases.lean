import AMAcrossLift

/-! First availability in the common prefix. A logical writer appears
at pack. Its provider image enters at land. A represented reader first
appears at copy. Inspections and end-of-run samples remain separate. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

variable {B : Launch} {v w : Pair.Trace B} {n m k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i : Event p} {e : z.source.g.E}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes h.cold q

def InBoth (z : Supplied u fit h done) (cold : v.state 0 = Pair.initial B)
    (k : Nat) (q : Posting w) (i : Event p) (e : z.source.g.E) :=
  Projects z cold k q i e ∧ W2.Full.prefixAt z k e

def ReachedAt (w : Pair.Trace B) (m k : Nat) (tick : Clocks → Nat) :=
  ∃ d, ∃ a : Channel.Visit w d m, tick a.clock < k

theorem bounds (b : Channel.Port w m) (q : Posting w) :
    b.visit.clock.pack ≤ b.writeTick q.tick ∧ b.visit.clock.land ≤ b.storeTick ∧
    b.visit.clock.copy ≤ b.readTick := by
  obtain ⟨d,x,t|f⟩ := b
  · have ord := x.line.ordered
    have issued := q.lower x.issue (q.done x.endAt).property
    rw [x.started] at issued
    cases t <;> simp only [Channel.Port.writeTick,Channel.Port.storeTick,Channel.Port.readTick,
      Channel.Visit.writeTick,Channel.Visit.deviceTick,Channel.Visit.readTick] <;> omega
  have ord := x.line.ordered
  change x.clock.pack ≤ x.clock.copy ∧ x.clock.land ≤ x.clock.copy ∧ x.clock.copy ≤ x.clock.copy
  omega

theorem Projects.progress (a : Projects z cold k q i e) (fixed0 : OnGraph z) :
    ∃ d, ∃ x : Channel.Visit w d m, x.clock.pack < k ∧
      (W2.Full.prefixAt z k e → x.clock.land < k) ∧
      ((program old).access i = .read → x.clock.copy < k) := by
  obtain ⟨b,choice⟩ := a.gates fixed0
  obtain ⟨packed,landed,copied⟩ := bounds b q
  have ord := b.visit.line.ordered
  refine ⟨b.d,b.visit,?_⟩
  rcases choice with ⟨_,_,times⟩|⟨wr,_,times⟩
  · have early := (times k).1.mp a.inside
    exact ⟨by omega,fun _ => by omega,fun _ => by omega⟩
  have early := (times k).1.mp a.inside
  refine ⟨Nat.lt_of_le_of_lt packed early,
    fun live => Nat.lt_of_le_of_lt landed ((times k).2.mp live),?_⟩
  rw [wr]
  intro bad
  contradiction

theorem Lift.landing (pair : Lift z n cold X Y) (fixed0 : OnGraph z)
    (le : k ≤ n) {d : D} (x : Channel.Visit w d m) (early : x.clock.pack < k) (f : F) :
    let write := (z.source.m d).writer x.row (.rdma f)
    ∃ i : Event p, Projects z cold k q i write ∧
      (program old).access i = .write ∧
      ∀ t, (byCut old t i ↔ x.clock.pack < t) ∧
        (W2.Full.prefixAt z t write ↔ x.clock.land < t) := by
  let b : Channel.Port w m := ⟨d,x,.data (.rdma f)⟩
  have g := b.gates z q q.tick fixed0.base.endpoint fixed0.host
  have live : byCut new k (b.wr q) := (g k).writeAt.mpr early
  obtain ⟨i,hit⟩ := pair.original.backward (b.wr q) ⟨live.1,
    Nat.lt_of_lt_of_le live.2 (Nat.mul_le_mul_left 2 le)⟩
  have a : Projects z cold k q i (b.write z.source) :=
    ⟨_,⟨(hit.stamp k).mpr live,live,hit.data⟩,.wr b⟩
  exact ⟨i,a,a.access.trans (b.physical z.source).1.write,
    fun t => ⟨(hit.stamp t).trans (g t).writeAt,(g t).device⟩⟩

theorem Lift.pull (pair : Lift z n cold X Y) (fixed0 : OnGraph z)
    (le : k ≤ n) {d : D} (x : Channel.Visit w d m) (early : x.clock.copy < k) (f : F) :
    ∃ i : Event p, InBoth z cold k q i (z.source.read d x.row f) ∧
      (program old).access i = .read := by
  let b : Channel.Port w m := ⟨d,x,.work f⟩
  have g := b.gates z q q.tick fixed0.base.endpoint fixed0.host k
  have live : byCut new k (b.rd q) := g.readAt.mpr early
  obtain ⟨i,hit⟩ := pair.original.backward (b.rd q) ⟨live.1,
    Nat.lt_of_lt_of_le live.2 (Nat.mul_le_mul_left 2 le)⟩
  have a : Projects z cold k q i (b.read z.source) :=
    ⟨_,⟨(hit.stamp k).mpr live,live,hit.data⟩,.rd b⟩
  have ready : b.ready k := by intro _ eq; cases eq
  exact ⟨i,⟨a,g.sample.mpr ⟨live,ready⟩⟩,a.access.trans (b.physical z.source).1.read⟩

theorem Lift.phases (pair : Lift z n cold X Y) (fixed0 : OnGraph z) (le : k ≤ n) :
    ((∃ i : Event p, ∃ e, Projects z cold k q i e) ↔ ReachedAt w m k Clocks.pack) ∧
    ((∃ i : Event p, ∃ e, InBoth z cold k q i e) ↔ ReachedAt w m k Clocks.land) ∧
    ((∃ i : Event p, ∃ e, InBoth z cold k q i e ∧ (program old).access i = .read) ↔
      ReachedAt w m k Clocks.copy) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨_,_,a⟩
    obtain ⟨d,x,lt,_⟩ := a.progress fixed0
    exact ⟨d,x,lt⟩
  · rintro ⟨d,x,early⟩
    obtain ⟨i,a,_⟩ := pair.landing fixed0 le x early (.x 7)
    exact ⟨i,_,a⟩
  · rintro ⟨_,_,a,live⟩
    obtain ⟨d,x,_,lt,_⟩ := a.progress fixed0
    exact ⟨d,x,lt live⟩
  · rintro ⟨d,x,early⟩
    have ord := x.line.ordered
    obtain ⟨i,a,_,when0⟩ := pair.landing fixed0 le x (by omega) (.x 7)
    exact ⟨i,_,a,(when0 k).2.mpr early⟩
  · rintro ⟨_,_,⟨a,_⟩,rd⟩
    obtain ⟨d,x,_,_,lt⟩ := a.progress fixed0
    exact ⟨d,x,lt rd⟩
  rintro ⟨d,x,early⟩
  obtain ⟨i,a,rd⟩ := pair.pull fixed0 le x early (.x 7)
  exact ⟨i,_,a,rd⟩

#assert_proof_axioms bounds
#assert_proof_axioms Projects.progress
#assert_proof_axioms Lift.landing
#assert_proof_axioms Lift.pull
#assert_proof_axioms Lift.phases
#print axioms Lift.phases
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
