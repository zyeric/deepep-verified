import ECPath

/-! The three releases protect different operations. Absolute input
tickets are per source. Output positions are merged. The private tile
requires a new issue on every hit, even before a ring wraps. -/
namespace EveningC
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Use XWord)
open CommVerify.EventGraph
variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {w : Gear v d n E A}
  {x y : Row v d n} {i j : Clocks}

/-- At the write for y, the previous read has already occurred. Its
writer can never be replaced by the new one, including on equal bits. -/
structure Returned (P : Program E A Nat) (X : Execution E Nat) (old read next : E) : Prop where
  same : P.address old = P.address next
  done : X.cause read next
  co : X.coherence old next
  notFuture : X.readsFrom read ≠ next
  different : old ≠ next

theorem returned {z r t : E} {value : Nat} (ok : Consistent P X)
    (past : Read P X r z value) (after : X.cause r t)
    (typed : P.access t = .write) (same : P.address z = P.address t) :
    Returned P X z r t := by
  have co := ok.causalWritesCoherent past.write typed same (ok.causeTrans past.earlier after)
  exact ⟨same,after,co,ok.noFutureSource past.read after,
    fun eq => ok.coherenceIrrefl _ (eq ▸ co)⟩

namespace Provider
variable (h : Provider v n a P X m w)
include h

theorem rdmaReturn (l : At x i) (r : At y j) (c : x.item.point.channel = y.item.point.channel)
    (s : x.item.source = y.item.source) (old : x.item.ticket < y.item.ticket)
    (slot : x.item.ticket%4 = y.item.ticket%4) (u : Use) :
    i.wait < j.pack ∧ x.item.ticket/4 < y.item.ticket/4 ∧
    Returned P X (m.writer x (.rdma u.field)) (m.read x (.rdma u.field))
      (m.writer y (.rdma u.field)) := by
  obtain ⟨ct,gen⟩ := Line.rdmaReuse l r c s old slot
  have eq : cell x (.rdma u.field) = cell y (.rdma u.field) := by simp [cell,c,s,slot]
  have plane := h.memory.rdma u.field
  refine ⟨ct,gen,returned h.flight.ok (h.passage x u).landing
    (h.ordered.recycle x y _ eq old) (plane.writer y) ?_⟩
  rw [plane.store,plane.store,eq]

theorem privateReturn (l : At x i) (r : At y j) (same : Owner x y)
    (old : x.item.point.index < y.item.point.index) (u : Use) :
    i.wait < j.copy ∧ (w.job x).copy.ordinal < (w.job y).copy.ordinal ∧
    Returned P X (w.fill x u.field) (w.pull x u.field) (w.fill y u.field) := by
  have mem := h.flight.buffer
  refine ⟨Reuse.stagingLine l r same.1 same.2 old,?_,returned h.flight.ok (h.passage x u).buffer
    (h.flight.reuse same old _) (mem.store y _) ?_⟩
  · rw [(h.flight.visit x).2.2.1,(h.flight.visit y).2.2.1]
    exact old
  · rw [mem.toTile,mem.toTile]
    simp only [Gear.place,same.1,same.2]

theorem peerReturn (l : At x i) (r : At y j) (same : Owner x y)
    (old : x.item.point.index < y.item.point.index)
    (slot : x.item.point.index%4 = y.item.point.index%4) (u : Use) :
    i.finish < j.copy ∧ x.item.point.index/4 < y.item.point.index/4 ∧
    Returned P X (m.writer x (.slot u)) (m.read x (.slot u)) (m.writer y (.slot u)) := by
  have b : Line v d x.r n y.item j := by rw [same.2]; exact r
  obtain ⟨ct,gen⟩ := Line.nvlReuse l b same.1 old slot
  have eq : cell x (.slot u) = cell y (.slot u) := by simp [cell,same.1,same.2,slot]
  have plane := h.memory.slot u
  refine ⟨ct,gen,returned h.flight.ok (h.passage x u).target
    (h.ordered.recycle x y _ eq old) (plane.writer y) ?_⟩
  change P.address (m.writer x (.slot u)) = _
  rw [plane.store,plane.store,eq]

theorem tileReturn (same : Owner x y) (old : x.item.point.index < y.item.point.index)
    (b : XWord) :
    Returned P X (m.writer x (.tile b)) (m.read x (.tile b)) (m.writer y (.tile b)) := by
  have eq : cell x (.tile b) = cell y (.tile b) := by simp [cell,same.1,same.2]
  have plane := h.memory.tile b
  refine returned h.flight.ok (h.hidden x b).staged (h.ordered.recycle x y _ eq old)
    (plane.writer y) ?_
  rw [plane.store,plane.store,eq]

end Provider

#assert_proof_axioms Provider.rdmaReturn
#assert_proof_axioms Provider.privateReturn
#assert_proof_axioms Provider.peerReturn
#assert_proof_axioms Provider.tileReturn
#print axioms Provider.peerReturn
end EveningC
