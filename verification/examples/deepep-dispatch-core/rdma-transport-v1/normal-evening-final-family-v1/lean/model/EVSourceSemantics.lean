import EVSourceOrder
import PMPrune

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceOrder
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

/-- Nonempty path using actual direct PO and actual, RF-sensitive synchronization.
Every vertex is required to belong to the selected cut. -/
def StepAt (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (k : Nat) (a b : Carrier z p) : Prop :=
  Live z p k a ∧ Live z p k b ∧
    ((added z p (Join.guarded u h.cold p n) H).programOrder a b ∨ SameSync z p a b)

theorem cutPath (g : Join.Recorded z p H Y) (live : Live z p k b) :
    Prune.Path code0 Y.readsFrom a b ↔ Chain (StepAt z p H k) a b := by
  constructor
  · intro path
    induction path with
    | po edge =>
      exact .edge ⟨g.past _ _ _ (g.actual.valid.programOrderCausal edge) live,live,.inl edge⟩
    | sync edge =>
      have c := Prune.forced g.actual.valid (.sync edge)
      exact .edge ⟨g.past _ _ _ c live,live,.inr ((syncAt g _ _).mp edge)⟩
    | step _ r left right =>
      exact .join (left (g.past _ _ _ (Prune.forced g.actual.valid r) live)) (right live)
  · intro path
    clear live
    induction path with
    | edge e => exact e.2.2.elim Prune.Path.po (fun h => .sync ((syncAt g _ _).mpr h))
    | join _ _ l r => exact .step l r

/-- Even the smallest candidate at fixed RF is consistent on the entire
    stream of actual restricted programs. Coherence and read data are kept. -/
def leanest (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) :=
  Prune.withOrder Y (Prune.Path (added z p (Join.guarded u h.cold p n) H) Y.readsFrom)

def Eligible (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y X : Execution (Carrier z p) Nat) :=
  let P := added z p (Join.guarded u h.cold p n) H
  Consistent P X ∧ X.readsFrom = Y.readsFrom ∧ X.readValue = Y.readValue ∧
    X.coherence = Y.coherence ∧
    ∀ k, _root_.W2.Mask.Past X (Live z p k) ∧
      Consistent (_root_.W2.Mask.program P (Live z p k))
        (_root_.W2.Mask.execution X (Live z p k))

theorem eligible (g : Join.Recorded z p H Y) : Eligible z p H Y (leanest z p H Y) := by
  have ok := Prune.minimum g.actual.valid
  refine ⟨ok,rfl,rfl,rfl,fun k => ⟨?_,?_⟩⟩
  · exact fun _ _ cause live => g.past _ _ _ (Prune.forced g.actual.valid cause) live
  exact (_root_.W2.Mask.exactRestriction ok).mpr
    ((_root_.W2.Mask.exactRestriction g.actual.valid).mp (g.actual.restriction k))

theorem necessaryAt (g : Join.Recorded z p H Y) (live : Live z p k b) :
    (∀ X, Eligible z p H Y X → X.cause a b) ↔ Chain (StepAt z p H k) a b := by
  rw [← cutPath g live]
  refine ⟨fun h => h _ (eligible g),?_⟩
  exact fun path X ok => (Prune.necessary g.actual.valid).mpr path X ok.1 ok.2.1

/-- These are precisely the outstanding input causes at live endpoints.
    Check endpoints and inserted edges require no additional assumptions. -/
def NativeAt (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (k : Nat) :=
  ∀ e f, Live z p k (.inl f) → z.source.g.x.cause e f →
    Chain (StepAt z p H k) (.inl e) (.inl f)

theorem completeAt (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) (k : Nat) :
    (∀ X, Eligible z p H Y X → ∀ a b, Live z p k b → Y.cause a b → X.cause a b) ↔
      NativeAt z p H k := by
  constructor
  · intro all e f live c
    exact (necessaryAt g live).mp (fun X ok => all X ok _ _ live ((g.actual.physical e f).mpr c))
  · intro native0 X ok a b live edge
    have path := explain fixed0 g live edge
    clear edge live
    induction path with
    | @edge r s step =>
      rcases step.2.2 with ins|given
      · exact ok.1.programOrderCausal (.inr ins)
      cases r <;> cases s
      · exact (necessaryAt g step.2.1).mpr (native0 _ _ step.2.1 given) X ok
      all_goals exact False.elim given
    | join _ _ l r => exact ok.1.causeTrans l r

theorem complete (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) :
    (∀ X, Consistent code0 X → X.readsFrom = Y.readsFrom →
      ∀ a b, Y.cause a b → X.cause a b) ↔ NativeAt z p H n := by
  refine ⟨fun tot => (completeAt fixed0 g n).mp ?_,?_⟩
  · exact fun X ok a b _ hit => tot X ok.1 ok.2.1 a b hit
  intro native0 X valid rf a b hit
  have path := (completeAt fixed0 g n).mpr native0 _ (eligible g) a b
    ((g.full n).mpr (Nat.le_refl _) _) hit
  exact (Prune.necessary g.actual.valid).mpr path X valid rf

#assert_proof_axioms cutPath
#assert_proof_axioms eligible
#assert_proof_axioms necessaryAt
#assert_proof_axioms completeAt
#assert_proof_axioms complete
#print axioms complete
end SourceOrder
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
