import AMReuseCases
import NWClients

/-! On the seven-token input the second channel has five consumed rows.
Its first and fifth deposits use slot zero. At .x 7 the actual changing
word distinguishes them even when the full public table is unchanged. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
open CommVerify.DeepEP.Normal (Q XWord)
open CommVerify.EventGraph (Execution)
open EveningC.SerialCut (execution)
open _root_.W2.Stream (Posting Ended Event fetch endedRow)
open Entrance Independent
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

theorem rowSeven {m q : Nat} {item : Item} (a : Actual good 0 1 m item)
    (point : item.point = ⟨1,q⟩) : item.row B 0 1 = 2 + q := by
  rcases item with ⟨pt,s,ticket,t,n⟩
  change pt = ⟨1,q⟩ at point
  subst pt
  have bound : ticket < (B.slice 1).total 0 s := a.action.range
  have empty : (B.slice 1).total 0 1 = 0 := by decide +kernel
  have only : s = 0 := by
    rcases two s with h|h
    · exact h
    rw [h,empty] at bound
    exact (Nat.not_lt_zero _ bound).elim
  subst s
  have zero : chose (good.channel 1) 0 1 1 n = 0 := by
    have le := Nat.le_trans (limits (good.channel 1) 0 1 1 n).2.1
      (limits (good.channel 1) 0 1 1 n).2.2
    rw [empty] at le
    exact Nat.eq_zero_of_le_zero le
  have atCopy : chose (good.channel 1) 0 1 0 n = ticket := (copyStep a.action.event).2.1
  have atSlot : issued (good.channel 1) 0 1 n = q := a.action.index
  have total := Q1.Progress.Output.sum (good.channel 1) 0 1 n
  rw [atSlot,atCopy,zero] at total
  change q = N9.CoordinatorWindow.hits ((B.slice 1).cfg 0 1) 0 ticket + 0 at total
  rw [Nat.add_zero] at total
  change base B 0 1 0 1 + N9.CoordinatorWindow.hits ((B.slice 1).cfg 0 1) 0 ticket = _
  have offset : base B 0 1 0 1 = 2 := by decide +kernel
  rw [offset,total]

structure Ticket (m q t value : Nat) (e : Ended good) : Prop where
  owner : e.issue.owner = (0,1,1)
  index : e.issue.j = q
  key : e.issue.item.key B = (0,t)
  destination : e.dest = (0,1,2+q)
  before : e.last < m
  word : e.issue.word Independent.payload.bytes (.x 7) = value

theorem hitSeven {m : Nat} (cold : good.state 0 = Pair.initial B) (done : good.Finished m)
    (q t value : Nat) (lt : q < 5) (keyAt : (Output.keys B 0 1)[2+q]? = some (0,t))
    (tag : DLayout.tag 0 t 7 = value) : ∃ e, Ticket m q t value e := by
  have total : taken (good.channel 1) 0 1 m = (B.slice 1).rows 0 1 :=
    ((done.complete 1).windows 0 1).2.1
  have inside : Consumed good 0 1 m ⟨1,q⟩ := by
    change q < taken (good.channel 1) 0 1 m
    rw [total,show (B.slice 1).rows 0 1 = 5 by decide +kernel]
    exact lt
  obtain ⟨item,a,place⟩ := origin cold inside
  obtain ⟨i,l⟩ := line cold a
  let x : Direct.Row good 0 m := ⟨1,item,a⟩
  let e := endedRow x l
  have address := rowSeven a place
  have hit := a.source
  rw [address,keyAt] at hit
  have key : item.key B = (0,t) := (Option.some.inj hit).symm
  have val : e.issue.word Independent.payload.bytes (.x 7) =
      Q.spec ((Independent.payload.bytes 0).input 1) (item.key B).1 (item.key B).2 (.x 7) :=
    congrFun (_root_.W2.Stream.result x l Independent.payload.bytes) (.x 7)
  rw [key] at val
  refine ⟨e,congrArg (fun pt : Point => ((0,pt.channel,1) : _root_.W2.Stream.Owner)) place,
    congrArg Point.index place,key,?_,l.ended,val.trans ((DLayout.seedWord B 0 1 0 t 7).trans tag)⟩
  change ((0,1,item.row B 0 1) : D × R × Nat) = (0,1,2+q)
  rw [address]

theorem outputUnaffected {L : Launch} {v : Pair.Trace L} {p : Posting v}
    {X Y : Execution (Event p) Nat} {e : Ended v} {w : XWord}
    (other : Others X Y (getPeer p e w)) : Cell Y = Cell X := by
  funext k d r s t j f a
  apply propext
  unfold Cell
  apply exists_congr
  intro row
  have ne : fetch p row f ≠ getPeer p e w := by intro eq; cases eq
  rw [(other _ ne).2]

theorem sevenReuse :
    ∃ m, ∃ h : Q1.Progress.Evening.Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Endpoint z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ e f, Ticket m 0 2 18 e ∧ Ticket m 4 6 26 f ∧
      ¬ good.Finished (e.last+1) ∧
      ∀ p : Posting good,
        let s := _root_.W2.Stream.trace Independent.payload.bytes h.cold p
        ∃ Y Z, Errors p e f 7 s Y Z ∧
          (execution s).readValue (getPeer p e 7) = 18 ∧ Y.readValue (getPeer p e 7) = 26 ∧
          (execution s).readValue (getPeer p f 7) = 26 ∧ Z.readValue (getPeer p f 7) = 18 ∧
          Cell Y = Visible z ∧ Cell Z = Visible z ∧
          Cell Y m = specification Independent.payload ∧
          Cell Z m = specification Independent.payload := by
  obtain ⟨m,h,first,main,accepted,_,answer,_⟩ := Examples.seven
  obtain ⟨e,left⟩ := hitSeven h.cold first.1 0 2 18 (by decide) (by decide +kernel)
    (by decide +kernel)
  obtain ⟨f,right⟩ := hitSeven h.cold first.1 4 6 26 (by decide) (by decide +kernel)
    (by decide +kernel)
  have owner := left.owner.trans right.owner.symm
  have gap : e.issue.j + 4 = f.issue.j := by rw [left.index,right.index]
  have before : e.last < f.last :=
    Nat.lt_trans (e.reuse f.issue owner (by omega) (by omega)) f.after
  have pending : ¬ good.Finished (e.last+1) := by
    intro stop
    have tooSoon := CompletedCuts.actual first.1.complete stop.complete
      ((f.byTime m).mp right.before)
    exact Nat.not_lt_of_ge before ((f.byTime (e.last+1)).mpr tooSoon)
  refine ⟨m,h,first,main,accepted,answer,e,f,left,right,pending,?_⟩
  intro p
  obtain ⟨Y,Z,wrong⟩ := errors Independent.payload h.cold p e f owner gap 7
  have span := _root_.W2.Stream.spans Independent.payload.bytes h.cold p
  have same := (main.data.trace p _ span.consistent).2
  have sameY := (outputUnaffected wrong.future.others).trans same
  have sameZ := (outputUnaffected wrong.stale.others).trans same
  have full := ((main.data.computed m).2.2.2 first.1).1
  exact ⟨Y,Z,wrong,left.word,wrong.future.loaded.trans right.word,right.word,
    wrong.stale.loaded.trans left.word,sameY,sameZ,(congrFun sameY m).trans full,
    (congrFun sameZ m).trans full⟩

#assert_proof_axioms rowSeven
#assert_proof_axioms hitSeven
#assert_proof_axioms outputUnaffected
#assert_proof_axioms sevenReuse
#print axioms sevenReuse
end Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
