import AMSharedCut

/-! The greatest agreement on the mapped subgraph for a family of
admissible clocks. A single execution realizes all the individually
possible device causes at once, without imposing these causes on
other executions. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Event Posting Issue byCut)
open EveningC.SerialCut (program)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 25500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {C : (Issue v → Nat) → Prop} {R : Event p → Event p → Prop}
    {X : Execution (Event p) Nat} {i j : Event p} {e f : z.source.g.E}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "base" => steps u h.cold p
local notation "obs" => raw u.bytes h.cold p
local notation "cap" => RobustFor u h.cold p
local notation "maskX" => _root_.W2.Mask.execution

def Aug (z : Supplied u fit h done) (p : Posting v) (C : (Issue v → Nat) → Prop)
    (i j : Event p) :=
  steps u h.cold p i j ∨ Sends p z.source i j ∧ RobustFor u h.cold p C i j

noncomputable def greatest (z : Supplied u fit h done) (p : Posting v) (C : (Issue v → Nat) → Prop) :=
  least (_root_.W2.Stream.trace u.bytes h.cold p) (Aug z p C)

local notation "rel" => Aug z p C
local notation "top" => greatest z p C

theorem augInside : Inside u h.cold z.source p rel :=
  fun _ _ edge => edge.imp_right And.left

theorem augBuilds : Builds u h.cold p rel :=
  fun _ _ edge => .edge (.inl edge)

theorem augValid (fixed0 : OnGraph z) :
    Consistent (ordered (program sch) rel) top :=
  tight (_root_.W2.Stream.spans u.bytes h.cold p) (FieldOrder.covers u h.cold p augBuilds)
    (freeInside done (fixed0.images p) fixed0.apart augInside)

theorem augClock (bound : ∀ t, C t → ByRead p t) (edge : (top).cause i j) : cap C i j := by
  intro t hit
  change Chain rel i j at edge
  apply edge.coarse (s := obs t)
  rintro a b (step|extra)
  · exact coarseLinks u.bytes h.cold p t (bound t hit) a b (inLinks u h.cold p a b step)
  exact extra.2 t hit

theorem augAgrees (fixed0 : OnGraph z) : Agrees z p top :=
  fun _ _ _ _ a b path => insideDevice done (fixed0.images p) fixed0.apart augInside a b path

theorem greatest_iff (fixed0 : OnGraph z) (bound : ∀ t, C t → ByRead p t)
    (a : Image p z.source i e) (b : Image p z.source j f) :
    (top).cause i j ↔ z.source.g.x.cause e f ∧ cap C i j :=
  ⟨fun edge => ⟨augAgrees fixed0 i j e f a b edge,augClock bound edge⟩,
    fun both => Chain.edge (.inr ⟨⟨e,f,a,b,both.1⟩,both.2⟩)⟩

structure Joint (z : Supplied u fit h done) (p : Posting v) (C : (Issue v → Nat) → Prop)
    (X : Execution (Event p) Nat) : Prop where
  running : Running z p (steps u h.cold p) X
  forward : Agrees z p X
  clocks : ∀ t, C t → (∀ k, MatchedCut z p t (steps u h.cold p) X k) ∧
    CalendarAt u h.cold t (steps u h.cold p) X

theorem joint_iff (fixed0 : OnGraph z) :
    Joint z p C X ↔
      Consistent (ordered (program sch) base) X ∧
      (∀ k, Carries z p X Issue.start k) ∧ ∀ t, C t → NoBack (obs t) X := by
  constructor
  · intro q
    exact ⟨q.running.exactRun.full.valid,(carries_iff _ fixed0).mpr q.forward,
      fun t hit => (q.running.calendar t).mp (q.clocks t hit)⟩
  rintro ⟨ok,all,clock⟩
  have act := running fixed0 (FieldOrder.self u h.cold p) ok
  exact ⟨act,(carries_iff _ fixed0).mp all,fun t hit => (act.calendar t).mpr (clock t hit)⟩

theorem greatestJoint (fixed0 : OnGraph z) (bound : ∀ t, C t → ByRead p t) :
    Joint z p C top := by
  have ok := augValid (p := p) (C := C) fixed0
  have valid : Consistent (ordered (program sch) base) top := by
    have span := _root_.W2.Stream.spans u.bytes h.cold p
    exact extend span (fun _ _ e => Chain.edge (.inl e)) (FieldOrder.covers u h.cold p augBuilds)
      (fun a b => .join a b) (chain_free ok)
  have run := running fixed0 (FieldOrder.self u h.cold p) valid
  exact ⟨run,augAgrees fixed0,fun t hit => (run.calendar t).mpr
    (fun _ _ _ _ cause => augClock bound cause t hit)⟩

theorem largest (fixed0 : OnGraph z) (bound : ∀ t, C t → ByRead p t)
    (a : Image p z.source i e) (b : Image p z.source j f)
    (q : Joint z p C X) (edge : X.cause i j) : (top).cause i j := by
  have left := ((fixed0.images p).domain i).mp ⟨e,a⟩
  have right := ((fixed0.images p).domain j).mp ⟨f,b⟩
  exact (greatest_iff fixed0 bound a b).mpr ⟨q.forward _ _ _ _ a b edge,
    fun t hit => ((q.running.calendar t).mp (q.clocks t hit)) i j left.1 right.1 edge⟩

theorem possibleMapped_iff (fixed0 : OnGraph z) (bound : ∀ t, C t → ByRead p t)
    (a : Image p z.source i e) (b : Image p z.source j f) :
    (∃ Y, Joint z p C Y ∧ Y.cause i j) ↔ z.source.g.x.cause e f ∧ cap C i j := by
  rw [← greatest_iff fixed0 bound a b]
  exact ⟨fun ⟨_,q,edge⟩ => largest fixed0 bound a b q edge,
    fun edge => ⟨_,greatestJoint fixed0 bound,edge⟩⟩

theorem greatestCut (fixed0 : OnGraph z) (bound : ∀ t, C t → ByRead p t)
    (a : Image p z.source i e) (b : Image p z.source j f)
    (t : Issue v → Nat) (k : Nat) :
    let A := byCut (obs t) k
    let D := W2.Full.prefixAt z k
    D e ∧ D f ∧ (maskX top A).cause i j ↔
      A i ∧ A j ∧ (maskX z.source.g.x D).cause e f ∧ cap C i j := by
  intro A D
  constructor
  · rintro ⟨ei,fj,ia,ja,edge⟩
    obtain ⟨pair,safe⟩ := (greatest_iff fixed0 bound a b).mp edge
    exact ⟨ia,ja,⟨ei,fj,pair⟩,safe⟩
  rintro ⟨ia,ja,⟨ei,fj,pair⟩,safe⟩
  exact ⟨ei,fj,ia,ja,(greatest_iff fixed0 bound a b).mpr ⟨pair,safe⟩⟩

#assert_proof_axioms augValid
#assert_proof_axioms greatest_iff
#assert_proof_axioms joint_iff
#assert_proof_axioms greatestJoint
#assert_proof_axioms largest
#assert_proof_axioms possibleMapped_iff
#assert_proof_axioms greatestCut
#print axioms possibleMapped_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
