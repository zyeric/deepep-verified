import EVMixFactor

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
open CommVerify.EventGraph (Program Execution Consistent)
open _root_.W2.Stream (Posting Event)
open _root_.W2.Mask (Backed exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p : Posting v}

private theorem timeOrder {a b x y k : Nat} (date1 : a / 2 = x) (date2 : b / 2 = y)
    (low : x < k) (high : ¬ y < k) : a < b := by omega

section Canonical
open W2.Full (Op)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
variable {d d' : D}

private theorem atNames {E : Type} (R : E → E → Prop) {a b c d : E}
    (left : a = c) (right : b = d) (step : R c d) : R a b := by
  cases left
  cases right
  exact step

private theorem atCutNames {E : Type} (S : E → Prop) (R : E → E → Prop)
    {a b c d : E} (left : a = c) (right : b = d)
    (step : S c → ¬ S d → R c d) (lo : S a) (hi : ¬ S b) : R a b := by
  cases left
  cases right
  exact step lo hi

/-- No inspection of the canonical cell provider is necessary here. -/
private theorem placed (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (s : Source v n u)
    (x : Visit v d n) (op : Op) :
    op.event (W2.Rise.connect fit h done s).source x.row =
      ⟨true,op.event s x.row⟩ := by
  cases op <;> rfl

private theorem cellStep (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (i j : EveningC.Reference.Event v n)
    (lt : (EveningC.Reference.time h.cold i).1 < (EveningC.Reference.time h.cold j).1) :
    (W2.Rise.model u fit h done).source.g.x.cause ⟨true,i⟩ ⟨true,j⟩ :=
  (cellCause_iff u fit h done i j).mpr (Or.inl lt)

private theorem fromTicks (x : Visit v d n) (y : Visit v d' n) (op op' : Op) (k : Nat)
    (lo : op.tick x.clock < k) (hi : ¬ op'.tick y.clock < k) :
    (model0).source.g.x.cause (op.event (model0).source x.row)
      (op'.event (model0).source y.row) :=
  atNames (model0).source.g.x.cause
    (placed fit h done cells0 x op) (placed fit h done cells0 y op')
    (cellStep u fit h done (op.event cells0 x.row) (op'.event cells0 y.row)
      (timeOrder (W2.Full.Canon.date u h.cold n x.row x.line op)
        (W2.Full.Canon.date u h.cold n y.row y.line op') lo hi))

/-- A strict separation of actual cell cuts suffices. There is no
comparison of two different fields merely because the cut is the same. -/
theorem nodes
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Recorded model0 p H Y)
    (x : Visit v d n) (y : Visit v d' n) (op op' : Op) (k : Nat)
    (earlier : Live model0 p k (node model0 p x op))
    (later : ¬ Live model0 p k (node model0 p y op')) :
    Y.cause (node model0 p x op) (node model0 p y op') := by
  have lo := (nodeGate fixed0 p x op k).mp earlier
  have hi : ¬ op'.tick y.clock < k := fun lt => later ((nodeGate fixed0 p y op' k).mpr lt)
  exact (g.actual.physical (op.event (model0).source x.row)
    (op'.event (model0).source y.row)).mpr
      (fromTicks (u := u) (fit := fit) (h := h) (done := done) x y op op' k lo hi)

theorem cross
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Recorded model0 p H Y)
    (x y : Checks p) (k : Nat) (earlier : Live model0 p k (.inl (H x)))
    (later : ¬ Live model0 p k (.inl (H y))) :
    Y.cause (.inl (H x)) (.inl (H y)) := by
  obtain ⟨d,a,eq,_⟩ := checkStore fixed0 g.binds g.run x
  obtain ⟨d',b,eq',_⟩ := checkStore fixed0 g.binds g.run y
  have left : (.inl (H x) : Carrier model0 p) = node model0 p a (.landing .mask) :=
    congrArg Sum.inl eq
  have right : (.inl (H y) : Carrier model0 p) = node model0 p b (.landing .mask) :=
    congrArg Sum.inl eq'
  exact atCutNames (Live model0 p k) Y.cause left right
    (nodes fixed0 g a b (.landing .mask) (.landing .mask) k) earlier later

#assert_proof_axioms nodes
#assert_proof_axioms cross
#print axioms cross
end Canonical
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
