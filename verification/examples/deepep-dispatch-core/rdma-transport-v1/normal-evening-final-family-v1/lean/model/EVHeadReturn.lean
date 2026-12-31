import EVReturned
import EVWireReuse

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open WireBridge
open Extra.Fifo (Cross)
open WireLog
set_option maxRecDepth 65536
set_option maxHeartbeats 670000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable {c : D} {q cut land send close report pack issue applyAt read request amount : Nat}
    {x y : Checks p}
local notation "rule" => Join.guarded u h.cold p m
local notation "orig" => Join.witness z p
local notation "mx0" => _root_.W2.Mask.execution
local notation "mp0" => _root_.W2.Mask.program

open CommVerify.DeepEP.Normal (Use)

/-- The first returned head is unique. A later use may sample a
larger prefix, with its own version and last read. -/
structure HeadAtRow (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (a : Visit v d m) (j : Nat) : Prop where
  first : HeadPublication z p H a j
  exact : ∀ k,
    (cutAt v k).NvlUnreclaimed a.row.item.point.channel d a.row.r a.row.item.point.index ↔
      a.clock.finish < k ∧ k ≤ j
  absent : ¬ (cutAt v m).NvlUnreclaimed a.row.item.point.channel d a.row.r a.row.item.point.index
  immediate : B.nvlLag = 0 → j = a.clock.finish
  uses : ∀ b : Visit v d m,
    b.row.item.point.channel = a.row.item.point.channel →
    b.row.r = a.row.r → a.row.item.point.index < b.row.item.point.index →
    a.row.item.point.index % 4 = b.row.item.point.index % 4 →
    ∃ write read, ReuseRelay z p H Y a b write read ∧ j ≤ write ∧
      (j = write ↔ returnedHead (v.channel a.row.item.point.channel) d a.row.r write ≤ a.row.item.point.index) ∧
      (j < write → returnedHead (v.channel a.row.item.point.channel) d a.row.r (j+1) <
        ((v.channel a.row.item.point.channel).owner d a.row.r b.clock.copy).nvlHead) ∧
      ∀ e : Use, ∀ k, ∀ T, Consistent (mp0 (WireBridge.code z p H) (slice z p k)) T →
        Observed v m k T →
        (Passing (mp0 (WireBridge.code z p H) (slice z p k)) T
          (.inl (node z p a .finish)) (.inr (headAt a.row.item.point.channel d a.row.r write))
          (.inr (headAskAt a.row.item.point.channel d a.row.r read)) (.inl (node z p b (.put e)))
          ((v.channel a.row.item.point.channel).owner d a.row.r b.clock.copy).nvlHead ↔ b.clock.copy < k)

theorem firstHead (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (a : Visit v d m) : ∃ j, HeadAtRow z p H Y a j ∧ ∀ l, HeadAtRow z p H Y a l → l = j := by
  obtain ⟨j,pub⟩ := onHead g a
  have life := g.visits d a
  have window (k : Nat) :
      (cutAt v k).NvlUnreclaimed a.row.item.point.channel d a.row.r a.row.item.point.index ↔
        a.clock.finish < k ∧ k ≤ j := by
    have active : slice z p k (.inr (headAt a.row.item.point.channel d a.row.r j)) ↔ j < k :=
      ⟨fun hit => hit.1,fun lt => ⟨lt,.inl pub.edge.1⟩⟩
    exact (nvlProtectedAt life pub k).trans (and_congr (life.dates .finish k)
      ((not_congr active).trans Nat.not_lt))
  refine ⟨j,⟨pub,window,fun past0 => Nat.not_le_of_gt pub.bounds.2 ((window m).mp past0).2,
    fun lag => (pub.uniqueTick _ (onHeadAtFinish g a lag).crossed).symm,?_⟩,
    fun _ x => pub.uniqueTick _ x.first.crossed⟩
  intro b chan lane later slot
  obtain ⟨write,r,flow⟩ := reuseRelay (x := a) (y := b) fixed0 g chan lane later slot
  let tr := v.channel a.row.item.point.channel
  let num := a.row.item.point.index
  let ret := returnedHead tr d a.row.r
  have mono (i k : Nat) (le : i ≤ k) : ret i ≤ ret k :=
    Evening.monotone tr (.nvlHead d a.row.r) le
  have val : ret (write+1) = (tr.owner d a.row.r b.clock.copy).nvlHead :=
    flow.selected.birth.value.trans flow.selected.cached.symm
  have high : num < ret (write+1) := Nat.lt_of_lt_of_eq flow.selected.room flow.selected.birth.value.symm
  have before : j ≤ write := Nat.le_of_lt_succ (Output.crosses mono pub.crossed high)
  refine ⟨write,r,flow,before,
    ⟨fun eq => eq ▸ pub.crossed.1,fun le => (pub.uniqueTick write ⟨le,high⟩).symm⟩,?_,?_⟩
  · intro late0
    have grow : ret write < ret (write+1) := Nat.lt_of_lt_of_eq
      (flow.selected.birth.first write (Nat.lt_succ_self _)) flow.selected.birth.value.symm
    exact Nat.lt_of_le_of_lt (mono _ _ late0) (Nat.lt_of_lt_of_eq grow val)
  intro e k T ok observed
  exact (replayRelay (flow.every e) ok observed).trans (nodeGate fixed0 p b (.put e) k)

#assert_proof_axioms firstHead
#print axioms firstHead
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
