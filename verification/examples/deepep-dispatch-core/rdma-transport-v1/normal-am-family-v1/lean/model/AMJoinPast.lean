import AMJoinLive

/-! Exact causal past is stronger than RF closure. The only
additional test is logical past on Seen. It suffices to test on
the representatives, even in the presence of unmapped controls. -/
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

theorem past_iff (fixed0 : OnGraph z) (F : Checks p → z.source.g.E)
    (run : Running z p R X) (agree : Realizes z p z.source.g.x.cause X) :
    Past (combined z p X F) (Live z p k) ↔
      ∀ i j, active sch i → X.cause i j → Seen z p k j → Seen z p k i := by
  constructor
  · rintro past i j on0 cause ⟨b,right,live⟩
    obtain ⟨a,left⟩ := (domain fixed0 i).mpr on0
    exact ⟨a,left,past a b ((sameCause fixed0 F run agree left right).mp cause) live⟩
  intro past
  have used (x : Checks p) : active sch x.val :=
    (domain fixed0 x.val).mp ⟨.inr x,rfl⟩
  have dev := fixed0.base.endpoint.data.timing.family.past k
  rintro (a|x) (b|y) edge live
  · exact dev a b edge live
  · obtain ⟨i,e,map0,le,next⟩ := edge
    have source : Live z p k (.inl e) :=
      (seen_iff fixed0 (i := i) (a := .inl e) map0).mp
        (past i y.val ((domain fixed0 i).mp ⟨.inl e,map0⟩) next ⟨.inr y,rfl,live⟩)
    rcases le with rfl|lt
    · exact source
    exact dev a e lt source
  · obtain ⟨i,e,map0,next,le⟩ := edge
    have source : Live z p k (.inl e) := by
      rcases le with rfl|lt
      · exact live
      exact dev e b lt live
    exact (seen_iff fixed0 (i := x.val) (a := .inr x) rfl).mp
      (past x.val i (used x) next ⟨.inl e,map0,source⟩)
  exact (seen_iff fixed0 (i := x.val) (a := .inr x) rfl).mp
    (past x.val y.val (used x) edge ⟨.inr y,rfl,live⟩)

theorem early (a : Channel.Port v n) : a.writeTick Issue.start ≤ a.storeTick := by
  obtain ⟨d,x,t|f⟩ := a
  · have ord := x.line.ordered
    have time := x.started
    cases t <;> simp only [Channel.Port.writeTick,Channel.Port.storeTick,
      Channel.Visit.writeTick,Channel.Visit.deviceTick] <;> omega
  exact Nat.le_refl _

theorem occurred (fixed0 : OnGraph z) (seen : Seen z p k i) : byCut obs k i := by
  obtain ⟨e|x,map0,live⟩ := seen
  · change Channel.Image p z.source i e at map0
    cases map0 with
    | rd a =>
      exact ((a.gates z p Issue.start fixed0.base.endpoint fixed0.host k).sample.mp live).1
    | wr a =>
      have g := a.gates z p Issue.start fixed0.base.endpoint fixed0.host k
      exact g.writeAt.mpr (Nat.lt_of_le_of_lt (early a) (g.device.mp live))
  change i = x.val at map0
  subst i
  exact live

#assert_proof_axioms past_iff
#assert_proof_axioms early
#assert_proof_axioms occurred
#print axioms occurred
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
