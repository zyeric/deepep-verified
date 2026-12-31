import AMJoinPayment

/-! For every selected ballot the actual landing reader and
the matching drain precede the new writer on this very augmented
graph. At the payment cut the old reader and drain are live and
the new writer is absent. No report or ballot is fabricated as a
physical event. -/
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
    {p : Posting v}
    {F : Checks p → z.source.g.E}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

open Native.Joint (Ballot Prior Permitted Chosen)
open EveningC.Reuse (Reserved)
variable {d c : D} {s : S} {r r' : R}
    {q q' t t' send land i close report vote issue applyAt read request amount pack newland : Nat}
    {x y : Checks p} {Y : Execution (Carrier z p) Nat}
local notation "strict0" => guarded u h.cold p n
local notation "chosen" => witness z p

variable {a b : Visit v d n}
open CommVerify.DeepEP.Normal (Use)
local notation "p0" => added z p strict0 F

theorem loadDrain (g : BasisGraph z p F Y) (a : Visit v d n)
    (f : CommVerify.DeepEP.Normal.F) :
    Y.cause (node z p a (.load f)) (node z p a .drain) := by
  obtain ⟨_,a1,a2,a3,a4,a5,a6,_⟩ := (g.visits d a).route f (.mask 0)
  have ok := g.actual.valid
  exact ok.causeTrans a1 (ok.causeTrans a2 (ok.causeTrans a3
    (ok.causeTrans a4 (ok.causeTrans a5 a6))))

structure Discharged (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (a b : Visit v d n) (close issue newland : Nat) : Prop where
  old : Life z p F Y a
  next : Life z p F Y b
  atIssue : Live z p issue (node z p a .drain)
  fields : ∀ f,
    let P := added z p (guarded u h.cold p n) F
    let L := Live z p issue
    let load0 := node z p a (.load f)
    let old0 := node z p a (.landing f)
    let wait0 := node z p a .drain
    let new0 := node z p b (.landing f)
    EveningC.Read (maskP P L) (maskX Y L) load0 old0 (a.word u (.rdma f)) ∧
      ¬ L new0 ∧ Y.coherence old0 new0 ∧
      (∀ k, (maskX Y (Live z p k)).cause load0 wait0 ↔ close < k) ∧
      (∀ k, (maskX Y (Live z p k)).cause wait0 new0 ↔ newland < k) ∧
      (∀ k, (maskX Y (Live z p k)).cause load0 new0 ↔ newland < k)

theorem discharge (g : BasisGraph z p F Y) (a b : Visit v d n)
    (old : EveningC.Identifies a.row c s r q) (next : EveningC.Identifies b.row c s r' q')
    (lt : q < q') (slot : q%4 = q'%4) (closing : a.clock.wait = close)
    (arrival : b.clock.land = newland) (paid : close < issue) (notYet : issue < newland) :
    Discharged z p F Y a b close issue newland := by
  have reuse0 := (g.reuse d a b).input (old.channel.trans next.channel.symm)
    (old.sender.trans next.sender.symm) (by rw [old.absolute,next.absolute]; exact lt)
    (by rw [old.absolute,next.absolute]; exact slot)
  have first := g.visits d a
  have last := g.visits d b
  have live : Live z p issue (node z p a .drain) :=
    (first.dates .drain issue).mpr (show a.clock.wait < issue by omega)
  refine ⟨first,last,live,?_⟩
  intro f P L read0 old0 wait0 new0
  have r0 : EveningC.Read p0 Y read0 old0 (a.word u (.rdma f)) :=
    deviceRead g.actual (readDevice a (.rdma f) z.source)
  have r1 : EveningC.Read p0 Y (node z p b (.load f)) new0 (b.word u (.rdma f)) :=
    deviceRead g.actual (readDevice b (.rdma f) z.source)
  have edge := loadDrain g a f
  have transfer : Y.cause wait0 new0 := (reuse0.2.2 f).1
  have ok := g.actual.valid
  have moved := ok.causeTrans edge transfer
  have loc : (p0).address old0 = (p0).address new0 := by
    change z.source.g.p.address ((z.source.m d).writer a.row (.rdma f)) =
      z.source.g.p.address ((z.source.m d).writer b.row (.rdma f))
    have compare := (g.run.full (⟨d,a,.data (.rdma f)⟩) (⟨d,b,.data (.rdma f)⟩)).2
    apply compare.slot.mpr
    change a.name (.rdma f) = b.name (.rdma f)
    simp only [Visit.name,old.channel,next.channel,old.sender,next.sender,old.absolute,next.absolute,slot]
  have time (k) : Live z p k new0 ↔ newland < k := by
    rw [← arrival]
    exact last.dates (.landing f) k
  refine ⟨Channel.retain (g.actual.restriction issue) r0 (g.past issue _ _ edge live),
    fun early => (Nat.not_lt_of_ge (Nat.le_of_lt notYet)) ((time issue).mp early),
    ok.causalWritesCoherent r0.write r1.write loc (ok.causeTrans r0.earlier moved),?_,?_,?_⟩
  · intro k
    rw [← closing]
    have test : Live z p k wait0 ↔ a.clock.wait < k := first.dates .drain k
    rw [← test]
    exact ⟨fun path => path.2.1,fun top => ⟨g.past k _ _ edge top,top,edge⟩⟩
  · intro k
    rw [← time]
    exact ⟨fun path => path.2.1,fun top => ⟨g.past k _ _ transfer top,top,transfer⟩⟩
  intro k
  rw [← time]
  exact ⟨fun path => path.2.1,fun top => ⟨g.past k _ _ moved top,top,moved⟩⟩

#assert_proof_axioms loadDrain
#assert_proof_axioms discharge
#print axioms discharge
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
