import AMJoinPast

/-! Prove predecessor closure of the union by the real clocks.
An inspection's sole basis predecessor is its selected landing.
The other direction uses the start schedule, never a delayed deposit. -/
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

theorem sent (fixed0 : OnGraph z) (edge : Sends p z.source i j)
    (live : Seen z p k j) : Seen z p k i := by
  obtain ⟨e,f,left,right,cause⟩ := edge
  have old := (seen_iff fixed0 (i := j) (a := .inl f) right).mp live
  exact ⟨.inl e,left,fixed0.base.endpoint.data.timing.family.past k e f cause old⟩

theorem step (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (edge : steps u h.cold p i j)
    (live : Seen z p k j) : Seen z p k i := by
  by_cases left : Inspects i
  · exact ⟨.inr ⟨i,left⟩,rfl,rawClosed u h.cold p Issue.start (startDelay p).byRead k i j
      (inFlow u h.cold p i j edge) (occurred fixed0 live)⟩
  rcases edge with adj|dep
  · by_cases right : Inspects j
    · let x : Checks p := ⟨j,right⟩
      have rd := checkReads u h.cold x
      have eq : i = (sch).fromWrite j :=
        (basis_source (_root_.W2.Stream.spans u.bytes h.cold p) rd).mp adj
      rw [eq]
      exact ⟨.inl (F x),binds x,(checkStore fixed0 binds run x).choose_spec.choose_spec.2.2.2
        Issue.start k (occurred fixed0 live)⟩
    have fx := fixed0.images p
    obtain ⟨e,first⟩ := (fx.domain i).mpr ⟨left_active adj.1,left⟩
    obtain ⟨f,last⟩ := (fx.domain j).mpr ⟨Deps.flowLive u h.cold p (.inl adj.1),right⟩
    exact sent fixed0 ⟨e,f,first,last,chainDevice done fx fixed0.apart first last
      (.edge (.inl adj))⟩ live
  exact sent fixed0 (selected z.source h.cold done dep) live

theorem pastExact (fixed0 : OnGraph z) (binds : Bound z p F) (k : Nat) :
    Past (combined z p (exactDevice z p) F) (Live z p k) := by
  have run := (unrestricted fixed0 p).1.running
  apply (past_iff fixed0 F run (reflectAll fixed0 p)).mpr
  intro i j on0 edge
  clear on0
  change Chain (Aug z p (fun _ => False)) i j at edge
  induction edge with
  | edge e =>
    rcases e with base|more
    · exact step fixed0 binds run base
    exact sent fixed0 more.1
  | join _ _ left right => exact fun live => left (right live)

#assert_proof_axioms sent
#assert_proof_axioms step
#assert_proof_axioms pastExact
#print axioms pastExact
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
