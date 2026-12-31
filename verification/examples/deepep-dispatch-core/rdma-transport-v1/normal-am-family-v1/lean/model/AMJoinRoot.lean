import AMJoinLift

/-! An additional dependency may touch an inspection if its
contracted endpoints are *strictly* ordered on the supplied graph.
This includes, but is not limited to, extra physical image edges. -/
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
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def Rooted (z : Supplied u fit h done) (p : Posting v) (R : Event p → Event p → Prop) :=
  ∀ i j, R i j → steps u h.cold p i j ∨ Strict u h.cold z.source i j

theorem sentStrict (fixed0 : OnGraph z) (edge : Sends p z.source i j) :
    Strict u h.cold z.source i j := by
  obtain ⟨x,y,left,right,xy⟩ := edge
  unfold Strict
  rw [untouched (fixed0.images p) left,untouched (fixed0.images p) right]
  exact ⟨x,y,left,right,xy⟩

theorem through (fixed0 : OnGraph z) (root : Rooted z p R)
    (path : Chain R i j) : Chain (steps u h.cold p) i j ∨ Strict u h.cold z.source i j := by
  have fx := fixed0.images p
  induction path with
  | edge e => exact (root _ _ e).imp_left Chain.edge
  | join _ _ a b =>
    rcases a with l|l <;> rcases b with r|r
    · exact .inl (l.join r)
    · exact .inr (rightJoin fx (chainWeak done fx fixed0.apart l) r)
    · exact .inr (leftJoin fx l (chainWeak done fx fixed0.apart r))
    exact .inr (leftJoin fx l (strictWeak r))

theorem feasible (fixed0 : OnGraph z) (root : Rooted z p R) : Acyclic R := by
  intro i path
  rcases through fixed0 root path with ordinary|⟨x,y,left,right,xy⟩
  · exact EveningC.SerialCut.irrefl _ (ordinary.clock (FieldOrder.chronological u h.cold p))
  have eq := ((fixed0.images p).exactPair _ _ _ _ left right).mp rfl
  subst y
  exact z.source.g.ok.causeIrrefl _ xy

theorem directed (fixed0 : OnGraph z) (root : Rooted z p R)
    {e f : z.source.g.E} (a : Channel.Image p z.source i e) (b : Channel.Image p z.source j f)
    (path : Chain R i j) : z.source.g.x.cause e f := by
  have fx := fixed0.images p
  rcases through fixed0 root path with ordinary|extra
  · exact chainDevice done fx fixed0.apart a b ordinary
  unfold Strict at extra
  rw [untouched fx a,untouched fx b] at extra
  obtain ⟨x,y,left,right,xy⟩ := extra
  have eq := (fx.exactPair _ _ _ _ left a).mp rfl
  have eq' := (fx.exactPair _ _ _ _ right b).mp rfl
  subst x y
  exact xy

theorem rootedRun (fixed0 : OnGraph z) (root : Rooted z p R) (g : Builds u h.cold p R)
    {S : Event p → Event p → Prop} (s : Builds u h.cold p S)
    (sub : ∀ i j, S i j → R i j) :
    Running z p S (least sch R) :=
  running fixed0 s (extend (_root_.W2.Stream.spans u.bytes h.cold p)
    (fun _ _ e => Chain.edge (sub _ _ e)) (FieldOrder.covers u h.cold p g)
    (fun a b => .join a b) (feasible fixed0 root))

#assert_proof_axioms sentStrict
#assert_proof_axioms through
#assert_proof_axioms feasible
#assert_proof_axioms directed
#assert_proof_axioms rootedRun
#print axioms rootedRun
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
