import NWBook
import NWFrontier

/-! A client of posting and delivery. No mixed projection, completion,
replay of proposals or vote agreement is used in this module. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent Program)
open Q1.Progress.Evening (AtRead Backed Birth monotone)
open Pulse (Node Reads Writes clock key number live source)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {c : D} {w : Word} {l : L} {n i j t : Nat} {a b r : Node}

theorem service_iff (v : Pair.Trace B) :
    (∃ X f, Stream v X ∧ Frontier v X f) ↔
      (∀ n, Backed v n) ∧ ∀ c, (v.channel c).Visible := by
  rw [← sourceService_iff]
  constructor
  · rintro ⟨X,_,s,g⟩
    exact ⟨X,s,g.arrives⟩
  rintro ⟨X,s,h⟩
  obtain ⟨f,g⟩ := (frontier_iff v X).mpr h
  exact ⟨X,f,s,g⟩

/-- A running reader can fall short of its instantaneous upper bound.
Its source still lies inside the propagated interval of versions. -/
theorem inside {f : Cursor} (s : Stream v X) (g : Frontier v X f)
    (ask : AtRead (v.channel c) i w l) :
    ∃ j, X.readsFrom (.get c w i l) = .put c w j ∧
      Birth (v.channel c) i w l j ∧
      w.value ((v.channel c).cut (f c w l i)) ≤ w.value ((v.channel c).cut j) ∧
      w.value ((v.channel c).cut j) ≤ w.value ((v.channel c).cut i) ∧
      (∀ k, Birth (v.channel c) i w l k → k = j) := by
  obtain ⟨j,b,rf,_⟩ := s.version (c := c) ask
  exact ⟨j,rf,b,Nat.le_trans (g.lower (c := c) s ask) (Nat.le_of_eq b.value.symm),
    monotone _ _ b.earlier,fun _ h => h.unique b⟩

/-- A concrete instance from any reachable pair state. The caller
supplies no hypotheses on samples, rates, votes or termination. -/
theorem roundService {x : Pair.State} (start : Pair.Reach B x) :
    ∃ X f, Stream (Pair.round start) X ∧ Frontier (Pair.round start) X f := by
  apply (service_iff _).mpr
  refine ⟨fun n => Q1.Progress.Evening.Current.backed ?_,
    fun c => (Pair.fair start c).visible⟩
  intro c i _
  change ((Pair.round start).state i c).values _ ((Pair.choose B i).atChannel c) = _
  unfold Choice.atChannel
  split <;> exact World.latestValues _ _ _

#assert_proof_axioms service_iff
#assert_proof_axioms inside
#assert_proof_axioms roundService
#print axioms roundService
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
