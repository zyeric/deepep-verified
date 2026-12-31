import W2POSparseTicks
import W2POIngress
import W2Saturation

/-! The old and new assemblies use the same Wrap.single witness. The
new one supports each prescribed pair, even with RF in the predecessor
relation. One calendar carries all fields and bytes for each row pair. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family Cone backward Ends bounded)
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

variable {n : Nat} (h : Q1.Progress.Evening.Provider Wrap.v n) (done : Wrap.v.Finished n)
    (a : Source Wrap.v n Wrap.input)

def PairwiseAt :=
  let q := product Wrap.fits h done a
  let z := q.placed.view (rings Wrap.input h done Wrap.fits)
  ∀ c d : D, ∃ x y : Direct.Row Wrap.v d n, ∃ old later : Clocks,
    x.r = 7 ∧ x.item.point.channel = c ∧ x.item.point.index = 5 ∧
    y.r = 7 ∧ y.item.point.channel = c ∧ y.item.point.index = 9 ∧
    Line Wrap.v d x.r n x.item old ∧ Line Wrap.v d y.r n y.item later ∧
    old.finish < later.copy ∧
    ∃ i j, (z.port d).Evidence x i old ∧ (z.port d).Evidence y j later ∧
      ∀ byte f, let src := (z.port d).capture.ingress j byte
                let dst := (Stack.output z d).writer x (.output f)
                let tm := ((z.port d).capture.network j.1).clock.atHit y.r j.2 byte
                dst = (z.port d).capture.ev i.1 x.r (.emit i.2 f) ∧
                old.finish < tm ∧ ¬ Cone q.source.g.p q.source.g.x src dst ∧
                ∃ seen, Family q.source.g.p q.source.g.x (PairMark dst src old.finish tm) seen

private theorem position {d r} {e : Item} {p : Safe.Plan} {j : p.Event r}
    (m : Bridge.Matches Wrap.B d e p r j) : e.point = DLayout.point p j := by
  change Point.mk e.point.channel e.point.index = Point.mk j.1 j.2.val
  rw [m.1,m.2.1]

theorem pairwise (proof : Wrap.Witness h done a) : PairwiseAt h done a := by
  let q := product Wrap.fits h done a
  let z := q.placed.view (rings Wrap.input h done Wrap.fits)
  intro c d
  obtain ⟨_,e,t,col,nine,uses,_⟩ := proof.2.2 c d
  let y : Direct.Row Wrap.v d n := ⟨7,e,col.actual⟩
  obtain ⟨x,w,lx,rx,cx,five,_,lt,_⟩ := uses.2.2
  have walk := DLayout.aligned (Wrap.input.bytes d) (z.controls d).layout h.cold
    done.complete (z.controls d).votes
  obtain ⟨i,ix,loc⟩ := Capture.locate walk x
  obtain ⟨j,jy,_⟩ := Capture.locate walk y
  have ev := (z.port d).evidence (x := y) jy col.line
  refine ⟨x,y,w,t,rx,cx,five,rfl,col.channel,nine,lx,col.line,lt,
    i,j,(z.port d).evidence (x := x) ix lx,ev,?_⟩
  intro byte f
  have dest : (Stack.output z d).writer x (.output f) =
      (z.port d).capture.ev i.1 x.r (.emit i.2 f) :=
    ((z.port d).capture.locations (x := x) loc f).2.1
  have chan : i.1 = j.1 := (congrArg Point.channel (position ix.matched)).symm.trans
    (cx.trans (col.channel.symm.trans (congrArg Point.channel (position jy.matched))))
  have low : i.2.val = 5 := (congrArg Point.index (position ix.matched)).symm.trans five
  have high : j.2.val = 9 := (congrArg Point.index (position jy.matched)).symm.trans nine
  have delay := Nat.lt_of_lt_of_le lt (ev.service byte).1
  have dist : i.2.val + 4 ≤ j.2.val := by rw [low,high]; decide
  have cut : Split q.source.g ((Stack.output z d).writer x (.output f))
      ((z.port d).capture.ingress j byte) := by
    rw [dest]
    exact sameQueue Wrap.fits h done a d (r := x.r) (s := y.r) i j byte f rx chan dist
  refine ⟨dest,delay,?_,cut.calendar (Nat.le_of_lt delay)⟩
  obtain ⟨_,old,future,past,rf⟩ := cut
  exact fun path => future (backward rf past path old)

def GroupMark {E : Type} (out : F → E) (hit : Chain.ByteIx → E) (early late : Nat)
    (e : E) (t : Nat) :=
  (∃ f, e = out f ∧ t = early) ∨ (∃ b, e = hit b ∧ t = late)

theorem together (g : Graph) (out : F → g.E) (hit : Chain.ByteIx → g.E)
    (early late : Nat) (le : early ≤ late) (lim : late < n)
    (apart : ∀ b f, ¬ Cone g.p g.x (hit b) (out f)) :
    Ends g.p g.x (GroupMark out hit early late) n := by
  refine (bounded g.ok).mpr ⟨?_,?_⟩
  · rintro _ _ _ _ (⟨f,rfl,rfl⟩|⟨b,rfl,rfl⟩) (⟨k,rfl,rfl⟩|⟨a,rfl,rfl⟩) path
    · exact Nat.le_refl _
    · exact le
    · exact False.elim (apart b k path)
    · exact Nat.le_refl _
  · rintro _ _ (⟨_,_,rfl⟩|⟨_,_,rfl⟩)
    · exact Nat.lt_of_le_of_lt le lim
    · exact lim

def PackedAt :=
  let q := product Wrap.fits h done a
  let z := q.placed.view (rings Wrap.input h done Wrap.fits)
  ∀ c d : D, ∃ x y : Direct.Row Wrap.v d n, ∃ old later : Clocks,
    x.r = 7 ∧ x.item.point.channel = c ∧ x.item.point.index = 5 ∧
    y.r = 7 ∧ y.item.point.channel = c ∧ y.item.point.index = 9 ∧
    Line Wrap.v d x.r n x.item old ∧ Line Wrap.v d y.r n y.item later ∧
    old.finish < later.copy ∧
    ∃ i j, (z.port d).Evidence x i old ∧ (z.port d).Evidence y j later ∧
      (∀ b, ((z.port d).capture.network j.1).clock.atHit y.r j.2 b = later.copy) ∧
      Ends q.source.g.p q.source.g.x (GroupMark
        (fun f => (Stack.output z d).writer x (.output f))
        ((z.port d).capture.ingress j) old.finish later.copy) n

theorem packed (proof : Wrap.Witness h done a) : PackedAt h done a := by
  let q := product Wrap.fits h done a
  let z := q.placed.view (rings Wrap.input h done Wrap.fits)
  intro c d
  obtain ⟨x,y,w,t,rx,cx,five,ry,cy,nine,lx,ly,lt,i,j,ex,ey,tests⟩ := pairwise h done a proof c d
  refine ⟨x,y,w,t,rx,cx,five,ry,cy,nine,lx,ly,lt,i,j,ex,ey,?_,?_⟩
  · let b := channels Wrap.input h done Wrap.fits
    have chosen : Bridge.Matches Wrap.B d y.item (b d).plan y.r j := ey.positions.matched
    have atHit := (Provided.anchor (b d) ly chosen).1
    have clock : ((z.port d).capture.network j.1).clock = (b d).clock j.1 :=
      q.placed.anchored d j.1
    change ∀ b, ((z.port d).capture.network j.1).clock.atHit y.r j.2 b = t.copy
    rw [clock]
    exact atHit
  · have small : t.copy < n := by
      have ord := ly.ordered
      have finish := ly.ended
      omega
    exact together q.source.g (fun f => (Stack.output z d).writer x (.output f))
      ((z.port d).capture.ingress j) w.finish t.copy (Nat.le_of_lt lt) small
      (fun b f => (tests b f).2.2.1)

theorem contrast :
    ∃ k, ∃ cut : Cut Wrap.v k, ∃ ready : Q1.Progress.Evening.Provider Wrap.v k,
    ∃ src : Source Wrap.v k Wrap.input,
      Wrap.Witness ready cut.done src ∧ Ingress.AtWitness src ready cut.done ∧
      PairwiseAt ready cut.done src ∧ PackedAt ready cut.done src ∧
      (∃ q : Supplied Wrap.input Wrap.fits ready cut.done,
        Entrance.SameGraph Wrap.input Wrap.fits ready cut.done src q ∧
        Wrap.Confirmed q ∧ q.Indexed ∧ q.Public) ∧
      let q := product Wrap.fits ready cut.done src
      Wrap.Confirmed q ∧ q.Indexed ∧ q.Public ∧
      ¬ Ordered.XFlow (q.placed.view (rings Wrap.input ready cut.done Wrap.fits))
        q.observers q.source.m q.source.write q.source.read := by
  obtain ⟨k,cut,ready,src,wit,_,base,q,client⟩ := Ingress.active
  obtain ⟨e,_,col⟩ := Wrap.witness cut 1 0 1
  let x : Direct.Row Wrap.v 0 k := ⟨7,e,col.actual⟩
  let out := product Wrap.fits ready cut.done src
  exact ⟨k,cut,ready,src,wit,base,pairwise ready cut.done src wit,packed ready cut.done src wit,
    ⟨q,client⟩,
    Wrap.confirm out,out.byKey,out.exported,missingFlow Wrap.fits ready cut.done src x⟩

#assert_proof_axioms pairwise
#assert_proof_axioms together
#assert_proof_axioms packed
#assert_proof_axioms contrast
#print axioms contrast
end Q1.Progress.Output.Dispatch.W2PO.Sparse
