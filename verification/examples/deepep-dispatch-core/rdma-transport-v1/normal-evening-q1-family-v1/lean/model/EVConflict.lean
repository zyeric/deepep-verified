import EVMixFactor

/-! For the Recorded data component even the new outgoing paths from
inspections preserve every old conflict direction. A later conflicting
writer is already covered by the old provider plane and by the logical
write/read interval. This argument does not apply to arbitrary control
reads, which may legitimately be stale. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
open CommVerify.EventGraph (Program Execution)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p : Posting v}
    {z : Supplied u fit h done} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "dataP" => added z p (Join.guarded u h.cold p n) H

theorem afterInspection (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (x : Checks p) (e : z.source.g.E) (co : Y.coherence (.inl (H x)) (.inl e)) :
    Y.cause (.inr x) (.inl e) := by
  obtain ⟨j,hit,order⟩ := laterWriter fixed0 g.binds g.run x e ((g.actual.physicalCo _ _).mp co)
  have old := g.run.exactRun
  have ok := old.full.valid
  have rd := checkReads u h.cold x
  obtain ⟨_,wr,eq⟩ := ok.coherenceTyped order
  have site : (sch).addr j = (sch).addr x.val := eq.symm.trans (ok.rfSameAddress rd)
  have compare := writeReadOrder (_root_.W2.Stream.spans u.bytes h.cold p)
    (i := j) (j := x.val) wr rd site
  apply (g.actual.logical x.val j (.inr x) (.inl e) rfl hit).mp
  rcases compare with prior|later
  · have back := (old.directions j x.val ⟨site,.inl ⟨wr,.inl rd⟩⟩).mpr prior
    exact (ok.noOlderSource rd back order).elim
  exact (old.directions x.val j ⟨site.symm,.inr ⟨rd,wr⟩⟩).mpr later

variable {C D0 : Type} {Q : Program C D0 Nat} {Z : Execution C Nat}
    {L : Carrier z p → C → Prop} {R : C → Carrier z p → Prop} {V : Nat → C → Prop}
local notation "mixedX" => Fuse.execution Y Z L R

theorem conflicts (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (t : Extra dataP Y Q Z L R (Live z p) V (anchor H))
    (a b : Carrier z p) (pair : conflict dataP a b) :
    (mixedX).cause (.inl a) (.inl b) ↔ Y.cause a b := by
  refine ⟨?_,fun edge => .one edge⟩
  intro path
  rcases t.leftCause a b path with old|first
  · exact old
  cases a with
  | inl => exact first
  | inr x =>
    have wr : (dataP).access b = .write := by
      rcases pair.2 with ⟨bad,_⟩|⟨_,good⟩
      · change (.read : CommVerify.EventGraph.Access) = .write at bad
        contradiction
      exact good
    cases b with
    | inr y =>
      change (.read : CommVerify.EventGraph.Access) = .write at wr
      contradiction
    | inl e =>
      have tab := checkRead g.actual fixed0 g.binds g.run x
      exact afterInspection fixed0 g x e
        (g.actual.valid.causalWritesCoherent tab.write wr pair.1 first)

theorem cutConflicts (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (t : Extra dataP Y Q Z L R (Live z p) V (anchor H))
    (k : Nat) (a b : Carrier z p) (pair : conflict dataP a b) :
    (_root_.W2.Mask.execution mixedX (Fuse.live (Live z p) V k)).cause (.inl a) (.inl b) ↔
    (_root_.W2.Mask.execution Y (Live z p k)).cause a b :=
  and_congr Iff.rfl (and_congr Iff.rfl (conflicts fixed0 g t a b pair))

#assert_proof_axioms afterInspection
#assert_proof_axioms conflicts
#assert_proof_axioms cutConflicts
#print axioms cutConflicts
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
