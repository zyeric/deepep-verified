import EVReadBack

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite
set_option maxRecDepth 32000
set_option maxHeartbeats 165000
set_option pp.proofs false

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

/-- Minimality of the actual mixed graph suffices. In the only mixed
    case with a physical destination the last witness is an image,
    followed by zero or one native cause. -/
private theorem destination {z : Supplied u fit h done}
    {L : Checks p → z.source.g.E} {U : Execution (Carrier z p) Nat}
    (fixed0 : OnGraph z) (g : Join.Recorded z p L U)
    (expose : z.source.g.E → Prop)
    (logical : ∀ (j : Event p) (b : z.source.g.E), Channel.Image p z.source j b → expose b)
    (physical : ∀ i j, z.source.g.x.cause i j → expose j)
    (a b : Carrier z p) (ca : U.cause a b) : Definite.Joined z p expose b := by
  have into := (g.lower _ _ g.run (whole fixed0 g.binds g.run g.actual.required)).2.1 a b ca
  cases a <;> cases b
  · exact physical _ _ into
  · exact True.intro
  · obtain ⟨j,w,m,_,post⟩ := into
    rcases post with rfl | edge
    · exact logical j _ m
    · exact physical _ _ edge
  · exact True.intro

local notation "model0" => W2.Rise.model u fit h done
local notation "actor0" => Carrier model0 p
local notation "visible0" => Definite.Joined model0 p (Exposed u fit h done)

def dormant (q : Posting v) (a : Carrier model0 q) := ¬ Definite.Joined model0 q (Exposed u fit h done) a

theorem noTail {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (a b : actor0) (edge : Y.cause a b) : ¬ dormant u fit h done p b := by
  intro no
  apply no
  exact destination u fit h done (p := p) (z := model0) (L := H) (U := Y)
    fixed0 g (Exposed u fit h done)
    (fun j w m => imageVisible u fit h done (p := p) (i := j) (e := w) m)
    (nativeOrder u fit h done).target a b edge

theorem linked {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) (a b : actor0)
    (eq : (added model0 p (Join.guarded u h.cold p n) H).address a = (added model0 p (Join.guarded u h.cold p n) H).address b) :
    dormant u fit h done p a ↔ dormant u fit h done p b := by
  have both : visible0 a ↔ visible0 b :=
    keyAddress u fit h done (p := p) (H := H) (Y := Y) g a b eq
  exact ⟨fun absent seen => absent (both.mpr seen),fun absent seen => absent (both.mp seen)⟩

#assert_proof_axioms destination
#assert_proof_axioms noTail
#assert_proof_axioms linked
#print axioms noTail
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
