import AMCollect
import AMRobustTest

/-! Close the mandatory field order with any chosen subset of the
device causes. Inspection nodes may be interior points of paths.
Contracting them loses at most a zero-length step. A path containing
even one extra device edge always has strict physical progress. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Posting Event)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {cold : v.state 0 = Pair.initial B} {p : Posting v}
    {s : Source v n u} {i j l : Event p} {e f : s.g.E}
    {R : Event p → Event p → Prop}

def Strict (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (s : Source v n u) {p : Posting v} (i j : Event p) :=
  Sends p s (rootOf u cold i) (rootOf u cold j)

theorem leftJoin (fx : Fixed p s cold) (a : Strict u cold s i j)
    (b : SendsWeak u cold s j l) : Strict u cold s i l := by
  obtain ⟨x,y,left,mid,xy⟩ := a
  obtain ⟨w,z,test,right,wz⟩ := b
  have eq := (fx.exactPair _ _ _ _ mid test).mp rfl
  subst w
  refine ⟨x,z,left,right,?_⟩
  rcases wz with rfl|yz
  · exact xy
  exact s.g.ok.causeTrans xy yz

theorem rightJoin (fx : Fixed p s cold) (a : SendsWeak u cold s i j)
    (b : Strict u cold s j l) : Strict u cold s i l := by
  obtain ⟨x,y,left,mid,xy⟩ := a
  obtain ⟨w,z,test,right,wz⟩ := b
  have eq := (fx.exactPair _ _ _ _ mid test).mp rfl
  subst w
  refine ⟨x,z,left,right,?_⟩
  rcases xy with rfl|xy
  · exact wz
  exact s.g.ok.causeTrans xy wz

theorem strictWeak (a : Strict u cold s i j) : SendsWeak u cold s i j := by
  obtain ⟨x,y,left,right,xy⟩ := a
  exact ⟨x,y,left,right,.inr xy⟩

def Inside (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (s : Source v n u) (p : Posting v) (R : Event p → Event p → Prop) :=
  ∀ i j, R i j → steps u cold p i j ∨ Sends p s i j

theorem classify (done : v.Finished n) (fx : Fixed p s cold) (sep : Separates s)
    (allowed : Inside u cold s p R) (path : Chain R i j) :
    Chain (steps u cold p) i j ∨ Strict u cold s i j := by
  induction path with
  | edge step =>
    rcases allowed _ _ step with mandatory|⟨x,y,left,right,xy⟩
    · exact .inl (.edge mandatory)
    right
    unfold Strict
    rw [untouched fx left,untouched fx right]
    exact ⟨x,y,left,right,xy⟩
  | join _ _ a b =>
    rcases a with l|l <;> rcases b with r|r
    · exact .inl (l.join r)
    · exact .inr (rightJoin fx (chainWeak done fx sep l) r)
    · exact .inr (leftJoin fx l (chainWeak done fx sep r))
    exact .inr (leftJoin fx l (strictWeak r))

theorem freeInside (done : v.Finished n) (fx : Fixed p s cold) (sep : Separates s)
    (allowed : Inside u cold s p R) : Acyclic R := by
  intro i path
  rcases classify done fx sep allowed path with ordinary|⟨x,y,left,right,xy⟩
  · exact EveningC.SerialCut.irrefl _ (ordinary.clock (FieldOrder.chronological u cold p))
  have eq := (fx.exactPair _ _ _ _ left right).mp rfl
  subst y
  exact s.g.ok.causeIrrefl _ xy

theorem insideDevice (done : v.Finished n) (fx : Fixed p s cold) (sep : Separates s)
    (allowed : Inside u cold s p R) (a : Image p s i e) (b : Image p s j f)
    (path : Chain R i j) : s.g.x.cause e f := by
  rcases classify done fx sep allowed path with ordinary|extra
  · exact chainDevice done fx sep a b ordinary
  unfold Strict at extra
  rw [untouched fx a,untouched fx b] at extra
  obtain ⟨x,y,left,right,xy⟩ := extra
  have eq := (fx.exactPair _ _ _ _ left a).mp rfl
  have eq' := (fx.exactPair _ _ _ _ right b).mp rfl
  subst x y
  exact xy

#assert_proof_axioms classify
#assert_proof_axioms freeInside
#assert_proof_axioms insideDevice
#print axioms insideDevice
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
