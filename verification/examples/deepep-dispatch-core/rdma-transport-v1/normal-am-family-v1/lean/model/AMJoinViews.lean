import AMJoinUniform
import AMJoinRoute

/-! The target execution and program have no original-posting
parameter. A retained read is a real read in the restricted target
exactly at its own gate. The source and payload refer to the original
execution, including for a mask inspection. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {q : Posting v} {m r : Event q} {e f : Carrier z q}
    {H : Checks q → z.source.g.E} {Y : Execution (Carrier z q) Nat}
local notation "later0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "strong" => guarded u h.cold q n
local notation "nowX" => witness z q
local notation "nowP" => added z q strong H
local notation "shows" => Represents z q

structure View (z : Supplied u fit h done) (q : Posting v) (H : Checks q → z.source.g.E)
    (Y : Execution (Carrier z q) Nat) (p : Posting v) (R : Event p → Event p → Prop)
    (X : Execution (Event p) Nat) : Prop where
  original : Running z p R X
  events : ∀ i : Event p, (∃ e, Represents z q i e) ↔
    active (_root_.W2.Stream.trace u.bytes h.cold p) i
  labels : ∀ i : Event p, ∀ e, Represents z q i e →
    let P := added z q (guarded u h.cold q n) H
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    s.access i = P.access e ∧ (s.access i = .write → s.value i = P.writeValue e) ∧
      ∀ k, Seen z p k i ↔ Live z q k e
  reads : ∀ i : Event p, ∀ e, Represents z q i e →
    (_root_.W2.Stream.trace u.bytes h.cold p).access i = .read →
    let P := added z q (guarded u h.cold q n) H
    let w := Y.readsFrom e
    Represents z q (X.readsFrom i) w ∧ EveningC.Read P Y e w (X.readValue i) ∧
    ∀ k, EveningC.Read (maskP P (Live z q k)) (maskX Y (Live z q k)) e w
      (X.readValue i) ↔ Seen z p k i
  pairs : ∀ i j : Event p, ∀ e f, Represents z q i e → Represents z q j f →
    let P := added z q (guarded u h.cold q n) H
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    (i = j ↔ e = f) ∧ (s.addr i = s.addr j ↔ P.address e = P.address f) ∧
    (X.coherence i j ↔ Y.coherence e f) ∧
    (conflict (EveningC.SerialCut.program s) i j → (X.cause i j ↔ Y.cause e f)) ∧
    ((witness z p).cause i j ↔ Y.cause e f) ∧
    (Chain (steps u h.cold p) i j → X.cause i j ∧ Y.cause e f) ∧
    (guarded u h.cold p n i j → P.programOrder e f)

theorem view (fixed0 : OnGraph z) (binds : Bound z q H) (chosen : Running z q strong nowX)
    (joint : Whole z q strong nowX H Y) (g : Builds u h.cold p R)
    (ok : Consistent orig X) : View z q H Y p R X := by
  have run := running fixed0 g ok
  have labs (i : Event p) (e : Carrier z q) (a : shows i e) :
      (sch).access i = (nowP).access e ∧
      ((sch).access i = .write → (sch).value i = (nowP).writeValue e) ∧
      ∀ k, Seen z p k i ↔ Live z q k e := by
    refine ⟨?_,?_,gate fixed0 a⟩
    · obtain ⟨m,l,b⟩ := a
      exact (l.access u h.cold done).trans (label _ H b)
    obtain ⟨m,l,b⟩ := a
    intro wr
    have typed0 := (l.access u h.cold done).symm.trans wr
    obtain ⟨_,_,_,val⟩ := writes H chosen b typed0
    exact (l.payload u h.cold done).trans val
  refine ⟨run,coverage fixed0 q,labs,?_,fun _ _ _ _ a b =>
    ⟨sameEvent fixed0 a b,uniformAddress fixed0 binds chosen a b,
      uniformPair chosen joint g run a b⟩⟩
  intro i e a rd P w
  obtain ⟨num,src⟩ := uniformRead chosen joint run a rd
  have old := run.exactRun.full.reads i rd
  have prior : X.cause (X.readsFrom i) i := by rw [old.source]; exact old.earlier
  have local0 : conflict (EveningC.SerialCut.program sch) (X.readsFrom i) i :=
    ⟨ok.rfSameAddress rd,.inl ⟨ok.rfIsWrite rd,.inl rd⟩⟩
  have earlier := ((uniformPair chosen joint g run src a).2.1 local0).mp prior
  have hit : EveningC.Read P Y e w (X.readValue i) :=
    EveningC.readOf joint.valid ((labs i e a).1.symm.trans rd) earlier rfl num.symm
  exact ⟨src,hit,fun k => (retained_iff (joint.restriction k) hit).trans (gate fixed0 a k).symm⟩

#assert_proof_axioms view
#print axioms view
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
