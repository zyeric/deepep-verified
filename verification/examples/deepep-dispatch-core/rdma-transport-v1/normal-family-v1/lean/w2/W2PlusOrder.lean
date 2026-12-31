import W2POSparseLive

/-! The exact comparison needed for all rows, without requiring a
whole ring of separation. The old batch endpoint precedes the index
of every row whose finish is strictly later. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Chain (Channel Reader ByteIx)
set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

section Trace
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
  (b : Consumer.Both v n u) (d c : D) (r : R)

structure PointAt (b : Consumer.Both v n u) (d c : D) (r : R) where
  index : ((Consumer.plan b d).q c r).I
  ticks : Clocks
  inside : ticks.finish < n
  earlier : ticks.copy < ticks.finish
  service : ∀ byte, ((b d).clock c).atHit r index byte = ticks.copy
  crossesAt : Q1.Progress.Extra.Fifo.Cross (taken (v.channel c) d r) ticks.finish index.val
  batch : ((Consumer.plan b d).q c r).batch index = taken (v.channel c) d r (ticks.finish+1)

theorem anchors (i : ((Consumer.plan b d).q c r).I) :
    ∃ p : PointAt b d c r, p.index = i := by
  obtain ⟨e,t,_,m,l,_,hit,_,_,_,batch⟩ := (b d).anchored c r i
  have event := l.path.finish
  have eq : e.point.channel = c := m.1
  have atIndex : e.point.index = i.val := m.2.1
  rw [eq,atIndex] at event
  have ord := l.ordered
  exact ⟨⟨i,t,l.ended,by omega,hit,event,batch⟩,rfl⟩

theorem reference {e : Item} {t : Clocks} (i : ((Consumer.plan b d).q c r).I)
    (l : Line v d r n e t) (pos : Bridge.Matches B d e (b d).plan r ⟨c,i⟩) :
    ∃ p : PointAt b d c r, p.index = i ∧ p.ticks = t := by
  obtain ⟨a,w,act,m,g,_,_,_,_,_,batch⟩ := (b d).anchored c r i
  have point : a.point = e.point := by
    change Point.mk a.point.channel a.point.index = Point.mk e.point.channel e.point.index
    rw [m.1,pos.1,m.2.1,pos.2.1]
  have id := act.byPoint l.observed point
  subst a
  have eq := g.unique l
  subst w
  have event := l.path.finish
  have ch : e.point.channel = c := pos.1
  have atIndex : e.point.index = i.val := pos.2.1
  rw [ch,atIndex] at event
  have ord := l.ordered
  exact ⟨⟨i,t,l.ended,by omega,(Provided.anchor (b d) l pos).1,event,batch⟩,rfl,rfl⟩

variable {b d c r}
theorem PointAt.gap (x y : PointAt b d c r) (lt : x.ticks.finish < y.ticks.finish) :
    ((Consumer.plan b d).q c r).batch x.index ≤ y.index.val := by
  rw [x.batch]
  exact Nat.le_trans (takenMono _ _ _ (x.ticks.finish+1) y.ticks.finish lt) y.crossesAt.1

theorem PointAt.sameCopy (x y : PointAt b d c r) (eq : x.index = y.index) :
    x.ticks.copy = y.ticks.copy := by
  rw [← x.service 0,← y.service 0,eq]
end Trace

section Serial
variable {a : Channel} {h : a.Valid} {c : D} {p : a.Packing}

/-- The actual native plane names the reader as well as the selected
token. Its queue orders emit before the first put of the next batch. -/
structure Exact (z : a.Joint h c p) : Prop extends Native z where
  reader : ∀ s, ∃ tag : z.flow.E s → Reader,
    ∀ r i b, tag ((z.flow.graph s).take r true i b) = r
  next : ∀ r, ∀ i j : (a.queue r).I, ∀ f k,
    (a.queue r).batch i ≤ j.val → (z.e r).cause (.emit i f) (.put j k)
  following : ∀ r, ∀ i j : (a.queue r).I, ∀ f k,
    (a.queue r).batch i ≤ j.val → (z.e r).cause (.emit i f) (.emit j k)

theorem emitNext {q : Q} {h : q.Valid} (t : Q.Plan h) (i j : q.I) (f k : F)
    (gap : q.batch i ≤ j.val) : t.lt (.emit i f) (.put j k) ∧ t.lt (.emit i f) (.emit j k) := by
  have pos := (h.partition j).1
  have hi : i.val < q.n := i.isLt
  simp only [Q.Plan.lt,Q.Plan.clock]
  constructor <;> omega

theorem actual (h : a.Valid) (c : D) (p : a.Packing) (t : a.Clock)
    (ready : ∀ r, t.Timed c r) (later : Output.Evening.Model.Later t) (prior : D → Nat → Nat)
    (init : Reader → Q.Cell → Nat) :
    Exact (Output.Evening.Model.joint h c p t ready later prior init) := by
  refine ⟨generated h c p t ready later prior init,?_,?_,?_⟩
  · intro s
    let tag : a.Mem s → Reader
      | .take r _ _ _ => r
      | _ => 0
    exact ⟨tag,fun _ _ _ => rfl⟩
  · intro r i j f k step
    exact (emitNext (Q.Credit.plan (Q.Record.valid (h.route r).sample.1)
      (h.route r).sample.2.2) i j f k step).1
  intro r i j f k step
  exact (emitNext (Q.Credit.plan (Q.Record.valid (h.route r).sample.1)
    (h.route r).sample.2.2) i j f k step).2

theorem preservedPack {p' : a.Packing} (eq : p = p') {z : a.Joint h c p}
    (ev : Exact z) : Exact (Original.changePack eq z) := by
  cases eq
  exact ev

theorem Exact.readers {z : a.Joint h c p} (ev : Exact z)
    {s t : D} (same : s = t) {r r' : Reader} {i : a.T s} {j : a.T t} {b e : ByteIx}
    (eq : HEq ((z.flow.graph s).take r true i b) ((z.flow.graph t).take r' true j e)) :
    r = r' := by
  subst t
  obtain ⟨tag,which⟩ := ev.reader s
  exact (which r i b).symm.trans ((congrArg tag (eq_of_heq eq)).trans (which r' j e))
end Serial

theorem parts {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (d c : D) : Exact (Original.parts b (run b) d c) :=
  preservedPack (Original.packing b d c)
    (actual ((b d).plan.valid c) c ((b d).plan.packed c) ((b d).clock c)
      ((b d).timed c) ((b d).later c) (fun _ _ => 0) (fun _ _ => 0))

#assert_proof_axioms anchors
#assert_proof_axioms reference
#assert_proof_axioms PointAt.gap
#assert_proof_axioms PointAt.sameCopy
#assert_proof_axioms emitNext
#assert_proof_axioms Exact.readers
#assert_proof_axioms parts
end Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
