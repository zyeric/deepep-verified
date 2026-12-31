import AMJoinRecorded

/-! A logical basis path survives into any consistent execution of the
    corresponding joined cut, using the Recorded execution to retain nodes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite

open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event active)
open Q1.Progress.Evening (Provider)
open Entrance Join

set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {m k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y Z : Execution (Carrier z p) Nat} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "logicalP" => EveningC.SerialCut.program sch
local notation "guard0" => Join.guarded u h.cold p m
local notation "code0" => added z p guard0 H
local notation "slice0" => _root_.W2.Mask.program code0 (Live z p k)

theorem ofBasis (g : Join.Recorded z p H Y) (ok : Consistent slice0 Z)
    (path : Chain (basis logicalP) i j) (left : Match z p i a) (right : Match z p j b) :
    Live z p k b → Z.cause a b := by
  have view0 := g.every p guard0 (Join.witness z p) (Join.buildsGuarded (h := h))
    g.run.exactRun.full.valid
  have matching (t : Event p) (live : active sch t) : ∃ c, Match z p t c := by
    obtain ⟨c, t', move, hit⟩ := (view0.events t).mpr live
    have same : t' = t := move.only rfl
    subst t'
    exact ⟨c, hit⟩
  have both : Y.cause a b ∧ (Live z p k b → Z.cause a b) := by
    induction path generalizing a b with
    | @edge x y edge =>
      have po : (code0).programOrder a b := .inr ⟨x, y, left, right, .inl (.inl edge)⟩
      have causal := g.actual.valid.programOrderCausal po
      exact ⟨causal, fun live => ok.programOrderCausal ⟨g.past k a b causal live, live, po⟩⟩
    | @join _ mid _ _ tail first last =>
      have used : active sch mid := by
        rcases tail.head with edge | ⟨_, edge, _⟩
        · exact left_active edge.1
        exact left_active edge.1
      obtain ⟨c, midHit⟩ := matching mid used
      have one := first left midHit
      have two := last midHit right
      exact ⟨g.actual.valid.causeTrans one.1 two.1, fun live =>
        ok.causeTrans (one.2 (g.past k c b two.1 live)) (two.2 live)⟩
  exact both.2

theorem conflictCause (g : Join.Recorded z p H Y) (ok : Consistent slice0 Z)
    (left : Match z p i a) (right : Match z p j b)
    (pair : conflict logicalP i j) (time : EveningC.SerialCut.prior sch i j)
    (live : Live z p k b) : Z.cause a b := by
  have path := basis_closes (Clocked.serial sch) (trace_ranked u.bytes h.cold p)
    i j ⟨time, pair⟩
  exact ofBasis g ok path left right live

#assert_proof_axioms ofBasis
#assert_proof_axioms conflictCause
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
