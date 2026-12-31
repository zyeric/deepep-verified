import W2CutClock
import BCrossPast
import O1Report

/-! The prefix stability of a consumed row is independent of whether
either continuation passes the monitor or ever completes. We compare
all eleven event times, including the held acquire interval. -/
namespace Q1.Progress.Output.Dispatch.W2Cut
open CommVerify.DeepEP.Normal
open Extra.Fifo (submitted landed)
open Native.Joint (CommonPast)
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat} {d : D} {r : R}
    {e g : Item} {x y : Clocks}
    {a : Q1.Progress.Input} {u z : Run a} {s : S} {q j i k : Nat}

theorem common (same : Viability.PairedSame v w n) (c : D) :
    CommonPast (v.channel c) (w.channel c) n :=
  ⟨fun _ le => (same.channel c).state le,(same.channel c).2⟩

theorem copyAcross (same : CommonPast u z n) (copy : Copy u d r s q j i) (lt : i < n) :
    Copy z d r s q j i := by
  refine ⟨(same.events lt d r).symm.trans copy.event,?_⟩
  rw [issued,Run.owner,← same.states i (Nat.le_of_lt lt)]
  exact copy.index

theorem wireAcross (same : CommonPast u z n) (wire : WirePath u d s q i k) (lt : k < n) :
    WirePath z d s q i k := by
  have atL (t) (le : t ≤ n) : landed u d s t = landed z d s t := by
    rw [Extra.Fifo.landed,same.states t le]
    rfl
  have atP (t) (le : t ≤ n) : submitted u d s t = submitted z d s t := by
    rw [Extra.Fifo.submitted,same.states t le]
    rfl
  have early := Nat.lt_trans wire.earlier lt
  have paid := Native.Joint.CommonPast.paidPast atP early wire.sent
  rw [atL (k+1) lt] at paid
  exact ⟨paid,(same.sites early).symm.trans wire.transmit,wire.earlier,
    Native.Joint.CommonPast.crossPast atL lt wire.delivery,(same.sites lt).symm.trans wire.arrive⟩

theorem observedAcross (same : Viability.PairedSame v w n) (row : Line v d r n e x) :
    Actual w d r n e := by
  have order := row.ordered
  have eq := row.action
  have history := common same e.point.channel
  refine ⟨row.observed.member,row.observed.locate,copyAcross history row.observed.action (by omega),?_⟩
  unfold Consumed taken
  rw [← history.states n (Nat.le_refl _)]
  exact row.observed.consumed

private theorem sameTick {p t : Option Nat} {i j : Nat}
    (one : p = some i) (two : t = some j) (eq : p = t) : i = j :=
  Option.some.inj (one.symm.trans (eq.trans two))

theorem timesAcross (same : Viability.PairedSame v w n)
    (left : Line v d r n e x) (right : Line w d r n e y) : x = y := by
  have ord := left.ordered
  have ord' := right.ordered
  have past := common same e.point.channel
  obtain ⟨_,pack,acquire,mark⟩ := past.install left.installation (by omega) right.installation
  obtain ⟨send,land⟩ := (wireAcross past left.wire (by omega)).unique right.wire
  obtain ⟨ia,ca,wa,_,pa,fa⟩ := atLine left
  obtain ⟨ib,cb,wb,_,pb,fb⟩ := atLine right
  obtain ⟨ic,cc,wc,_,pc,fc⟩ :=
    partialClocks (same.channel e.point.channel) d r e.source e.ticket e.point.index
  have finish := sameTick fa fb fc
  have read : x.read = y.read := by
    rcases Nat.lt_trichotomy x.read y.read with lt|eq|gt
    · have held := (left.path.held y.read lt (by omega)).1
      rw [pending,past.states y.read (by omega)] at held
      have impossible := right.path.receive.free.symm.trans held
      contradiction
    · exact eq
    · have held := (right.path.held x.read gt (by omega)).1
      rw [pending,← past.states x.read (by omega)] at held
      have impossible := left.path.receive.free.symm.trans held
      contradiction
  have inspect := sameTick ia ib ic
  have copy := sameTick ca cb cc
  have wait := sameTick wa wb wc
  have publish := sameTick pa pb pc
  cases x
  cases y
  simp only [Clocks.mk.injEq]
  exact ⟨pack,acquire,mark,send,land,inspect,copy,wait,publish,read,finish⟩

theorem lineAcross (cold : v.state 0 = Pair.initial B) (same : Viability.PairedSame v w n)
    (le : n ≤ m) (row : Line v d r n e x) : Line w d r m e x := by
  obtain ⟨y,other⟩ := Output.line (same.1.symm.trans cold) (observedAcross same row)
  rw [timesAcross same row other]
  exact keepLine le other

theorem pointAcross (cold : v.state 0 = Pair.initial B) (same : Viability.PairedSame v w n)
    (left : Line v d r n e x) (right : Line w d r m g y)
    (slot : e.point = g.point) : e = g ∧ x = y := by
  have kept := lineAcross cold same (Nat.le_refl n) left
  obtain rfl := kept.observed.byPoint right.observed slot
  exact ⟨rfl,kept.unique right⟩

theorem readAcross (cold : v.state 0 = Pair.initial B) (same : Viability.PairedSame v w n)
    (le : n ≤ m) (point : Point)
    (hit : (observe v point.channel d r n).read B d r point = some e) :
    (observe w point.channel d r m).read B d r point = some e := by
  obtain ⟨row,atPoint⟩ := (observedRead cold d r n point e).mp hit
  obtain ⟨x,h⟩ := Output.line cold row
  exact (observedRead (same.1.symm.trans cold) d r m point e).mpr
    ⟨(lineAcross cold same le h).observed,atPoint⟩

#assert_proof_axioms common
#assert_proof_axioms copyAcross
#assert_proof_axioms wireAcross
#assert_proof_axioms observedAcross
#assert_proof_axioms timesAcross
#assert_proof_axioms lineAcross
#assert_proof_axioms pointAcross
#assert_proof_axioms readAcross
#print axioms timesAcross
#print axioms readAcross
end Q1.Progress.Output.Dispatch.W2Cut
