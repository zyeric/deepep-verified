import O1Bytes
import O1Ordinal

/-! Count each earlier domain word actually read in this queue. The
caller supplies the encoded base. A bad current domain fails closed.
Each previous read belongs to the same consumed prefix. -/
namespace Q1.Progress.Output.Direct
open CommVerify.EventGraph
open scoped Classical
abbrev ReceiverLane := CommVerify.DeepEP.Normal.Lane
variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {a : Bytes B d} {X : Execution E Nat} {m : Map v d n E A}

def domain (X : Execution E Nat) (m : Map v d n E A) (lane : ReceiverLane)
    (x : Row v d n) : Nat := X.readValue (m.read x (.slot (.domain lane)))

noncomputable def previous (cold : v.state 0 = Pair.initial B) (X : Execution E Nat)
    (m : Map v d n E A) (lane : ReceiverLane) (x : Row v d n) (i : Nat) :=
  if h : Consumed v d x.r n ⟨x.item.point.channel,i⟩ then
    let w := origin cold h
    domain X m lane ⟨x.r,w.choose,w.choose_spec.1⟩
  else 2

noncomputable def scatter (cold : v.state 0 = Pair.initial B) (X : Execution E Nat)
    (m : Map v d n E A) (lane : ReceiverLane) (x : Row v d n) : Option Nat :=
  let s := domain X m lane x
  if h : s < 2 then
    let ds := (List.range x.item.point.index).map (previous cold X m lane x)
    some (base B d x.r ⟨s,h⟩ x.item.point.channel + ds.count s)
  else none

variable {lane : ReceiverLane} (cold : v.state 0 = Pair.initial B)
  (real : ∀ y, domain X m lane y = y.item.source.val)
include real

theorem history (x : Row v d n) :
    (List.range x.item.point.index).map (previous cold X m lane x) =
      ((ledger (v.channel x.item.point.channel) d x.r n).take x.item.point.index).map
        (fun z => z.source.val) := by
  have inside : x.item.point.index < taken (v.channel x.item.point.channel) d x.r n :=
    x.actual.consumed
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map,List.getElem?_map]
  by_cases lt : i < x.item.point.index
  · have on : Consumed v d x.r n ⟨x.item.point.channel,i⟩ := Nat.lt_trans lt inside
    let w := origin cold on
    have hit := actualMark cold w.choose_spec.1
    rw [w.choose_spec.2] at hit
    rw [List.getElem?_range lt,Option.map_some,List.getElem?_take_of_lt lt,hit,Option.map_some]
    rw [previous,dite_eq_left on,real]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
    rfl

theorem position (x : Row v d n) :
    scatter cold X m lane x = some (x.item.row B d x.r) := by
  unfold scatter
  dsimp only
  rw [real x,dite_eq_left x.item.source.isLt,history cold real,List.count_eq_countP,List.countP_map]
  have eq : (fun m : Mark => m.source.val == x.item.source.val) =
      (fun m : Mark => m.source == x.item.source) := by
    funext y
    exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
  simp only [Function.comp_def,eq]
  exact congrArg some (x.actual.ordinal cold)

omit real in
theorem scatter_ok (all : ∀ x, Observed X m a x) (lane : ReceiverLane) (x : Row v d n) :
    scatter cold X m lane x = some (x.item.row B d x.r) :=
  position cold (lane := lane) (fun y => ((all y).metadata lane).1) x

#assert_proof_axioms history
#assert_proof_axioms position
#assert_proof_axioms scatter_ok
end Q1.Progress.Output.Direct
