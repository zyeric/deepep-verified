import AMSep
import NWSharp

/-! A wrap on each queue separates the caller's local PO from serial PO
even when *all* old edges except exits from output cells are mandatory.
Apply the same first-success endpoint and the same pair of stream
executions to all fields and cuts. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Execution Access)
open Entrance Retag
open _root_.W2.Stream (Posting Event Ended Issue Place fetch fill date endedRow issuedRow)
open EveningC.SerialCut (Schedule program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000

def isOutput : Place → Prop
  | .inr (.inr (.inr (.inr _))) => True
  | _ => False

theorem nonoutput_keep {E : Type} {s : EveningC.SerialCut.Schedule E Place} {i j : E}
    (ordinary : ¬ isOutput (s.addr i)) (edge : (program s).programOrder i j) :
    keepPO (program s) isOutput i j :=
  ⟨edge,fun h => False.elim (ordinary h)⟩

section
variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem outputSeparation (e : Ended v) (i : Issue v) (gap : e.last < i.start)
    {R0 : Event p → Event p → Prop}
    (sub : ∀ x y, R0 x y → keepPO (program sch) isOutput x y) (f : F) :
    SplitAt sch R0 (prune (program sch) isOutput (execution sch))
      (promote (program sch) isOutput (execution sch))
      (fetch p e f) (fill p i f) e.last i.start := by
  have early : date sch (fetch p e f) e.last := by
    refine ⟨?_,?_⟩
    · change Access.read ≠ .other
      decide
    change 2 * e.last / 2 = e.last
    omega
  have late : date sch (fill p i f) i.start := by
    refine ⟨?_,?_⟩
    · change Access.write ≠ .other
      decide
    change 2 * i.start / 2 = i.start
    omega
  exact separate (_root_.W2.Stream.spans u.bytes cold p) sub early late gap trivial (fun h => h)

variable {d : D} {n k : Nat} (x y : Direct.Row v d n)

def rowsApart (k : Nat) (X : Execution (Event p) Nat) : Prop :=
  ∀ f : F,
    Cell X k d x.r (x.item.key B).1 (x.item.key B).2 (x.item.row B d x.r) f
      ((u.bytes d).value x f) ∧
    ∀ a, ¬ Cell X k d y.r (y.item.key B).1 (y.item.key B).2 (y.item.row B d y.r) f a

theorem atGap {i j : Clocks} (l : EveningC.At x i) (r : EveningC.At y j)
    (inside : i.finish < k) (outside : ¬ Actual v d y.r k y.item)
    {X : Execution (Event p) Nat} (same : X.readValue = (execution sch).readValue) :
    rowsApart u p x y k X := by
  intro f
  refine ⟨⟨endedRow x l,inside,rfl,rfl,rfl,rfl,?_⟩,?_⟩
  · rw [same]
    exact congrFun (_root_.W2.Stream.result x l u.bytes) f
  rintro a ⟨e,earlier,_,_,_,dest,_⟩
  have eq : e = endedRow y r := e.dense _ dest
  subst e
  exact outside (((endedRow y r).byTime k).mp earlier)

end

theorem wrapSep :
    ∃ m, ∃ h : Q1.Progress.Evening.Provider Wrap.v m, ∃ first : First Wrap.v m,
      let a := W2.Full.Canon.cells Wrap.input h.cold m
      let z := W2.Rise.model Wrap.input Wrap.fits h first.1
      let old := layered Wrap.fits h first.1 a
      Online.packed Wrap.v m = (m,.accepted) ∧ Endpoint z ∧
      MinimalWrap old ∧ StrictGap z old ∧
      ∀ c d, ∃ x y : Direct.Row Wrap.v d m, ∃ i j : Clocks,
        x.item.point.channel = c ∧ y.item.point.channel = c ∧
        x.r = 7 ∧ y.r = 7 ∧ x.item.point.index = 5 ∧ y.item.point.index = 9 ∧
        i.finish < j.copy ∧ ¬ Wrap.v.Finished (i.finish+1) ∧
        ∃ l : EveningC.At x i, EveningC.At y j ∧
        ∀ p : Posting Wrap.v,
          let s := _root_.W2.Stream.trace Wrap.input.bytes h.cold p
          let Y := prune (program s) isOutput (execution s)
          let Z := promote (program s) isOutput (execution s)
          Cell Y = Visible z ∧ Cell Z = Visible z ∧
          Cell Y m = specification Wrap.input ∧ Cell Z m = specification Wrap.input ∧
          rowsApart Wrap.input p x y (i.finish+1) Y ∧
          rowsApart Wrap.input p x y (i.finish+1) Z ∧
          ∀ R0 : Event p → Event p → Prop,
            (∀ u w, R0 u w → keepPO (program s) isOutput u w) →
            ∀ f, SplitAt s R0 Y Z (fetch p (endedRow x l) f)
              (fill p (issuedRow y) f) i.finish j.copy := by
  obtain ⟨m,h,first,accept,main,_,_,small,_,sharpGap⟩ := sharp
  refine ⟨m,h,first,accept,main,small,sharpGap,?_⟩
  intro c d
  obtain ⟨x,y,i,j,cx,cy,rx,ry,five,nine,_,l,r,lt,_,absent,pending,_⟩ := small c d
  refine ⟨x,y,i,j,cx,cy,rx,ry,five,nine,lt,pending,l,r,?_⟩
  intro p
  have ok := _root_.W2.Stream.spans Wrap.input.bytes h.cold p
  have same := (main.data.trace p _ ok.consistent).2
  have full := (congrFun same m).trans (((main.data.computed m).2.2.2 first.1).1)
  refine ⟨same,same,full,full,
    atGap Wrap.input h.cold p x y l r (Nat.lt_succ_self _) absent rfl,
    atGap Wrap.input h.cold p x y l r (Nat.lt_succ_self _) absent rfl,?_⟩
  intro R0 sub f
  have tick : j.copy = (issuedRow y).start := r.action
  have gap : (endedRow x l).last < (issuedRow y).start := Nat.lt_of_lt_of_eq lt tick
  have sep := outputSeparation Wrap.input h.cold p (endedRow x l) (issuedRow y) gap sub f
  rw [← tick] at sep
  exact sep

#assert_proof_axioms nonoutput_keep
#assert_proof_axioms outputSeparation
#assert_proof_axioms atGap
#assert_proof_axioms wrapSep
#print axioms wrapSep
end Q1.Progress.Output.Dispatch.Late.Night.AM
