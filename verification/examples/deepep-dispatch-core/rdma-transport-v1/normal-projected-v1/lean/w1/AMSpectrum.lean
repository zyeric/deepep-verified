import AMSplice

/-! Characterization of every realizable relation on the marked
device accesses. No conditions are imposed off the marked set.
Any transitive choice between the forced and the attainable pairs
has a least extension to a full logical execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Event Posting Issue)
open EveningC.SerialCut (program)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 25500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {C : (Issue v → Nat) → Prop} {M : z.source.g.E → z.source.g.E → Prop}
    {X : Execution (Event p) Nat} {i j : Event p} {e f : z.source.g.E}
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "base" => steps u h.cold p
local notation "obs" => raw u.bytes h.cold p
local notation "cap" => RobustFor u h.cold p
local notation "rel" => splice p z.source base M
local notation "X₀" => least sch rel

def Realizes (z : Supplied u fit h done) (p : Posting v) (M : z.source.g.E → z.source.g.E → Prop)
    (X : Execution (Event p) Nat) :=
  ∀ i j e f, Image p z.source i e → Image p z.source j f → (X.cause i j ↔ M e f)

structure Admissible (z : Supplied u fit h done) (p : Posting v) (C : (Issue v → Nat) → Prop)
    (M : z.source.g.E → z.source.g.E → Prop) : Prop where
  deadlines : ∀ t, C t → ByRead p t
  lower : Contains p z.source (steps u h.cold p) M
  trans : Composes z.source M
  upper : ∀ i j e f, Image p z.source i e → Image p z.source j f → M e f →
    z.source.g.x.cause e f ∧ RobustFor u h.cold p C i j

theorem Joint.deadlines (q : Joint z p C X) : ∀ t, C t → ByRead p t := by
  intro t hit
  exact FieldOrder.deadlines u h.cold p t (FieldOrder.self u h.cold p)
    q.running.exactRun.full.valid ((q.running.calendar t).mp (q.clocks t hit))

theorem admissible (fixed0 : OnGraph z) (q : Joint z p C X) (rep : Realizes z p M X) :
    Admissible z p C M := by
  have ok := q.running.exactRun.full.valid
  refine ⟨q.deadlines,fun i j e f a b path => (rep i j e f a b).mp (path.causal ok),?_,?_⟩
  · intro e f g a b c ef fg
    obtain ⟨i,l⟩ := ((fixed0.images p).range _).mpr a
    obtain ⟨j,m⟩ := ((fixed0.images p).range _).mpr b
    obtain ⟨k,r⟩ := ((fixed0.images p).range _).mpr c
    exact (rep i k e g l r).mp
      (ok.causeTrans ((rep i j e f l m).mpr ef) ((rep j k f g m r).mpr fg))
  intro i j e f a b edge
  exact (possibleMapped_iff fixed0 q.deadlines a b).mp ⟨_,q,(rep i j e f a b).mpr edge⟩

theorem beneath (good : Admissible z p C M) : ∀ i j, rel i j → Aug z p C i j := by
  rintro i j (base0|⟨e,f,a,b,key⟩)
  · exact .inl base0
  obtain ⟨edge,time⟩ := good.upper i j e f a b key
  exact .inr ⟨⟨e,f,a,b,edge⟩,time⟩

theorem concrete (fixed0 : OnGraph z) (good : Admissible z p C M) :
    Joint z p C X₀ ∧ Realizes z p M X₀ ∧
      ∀ Y, Joint z p C Y → Realizes z p M Y → ∀ x y, (X₀).cause x y → Y.cause x y := by
  have top := greatestJoint fixed0 good.deadlines
  have grow {x y} (path : Chain rel x y) : (greatest z p C).cause x y :=
    path.enlarge (beneath good)
  have gen : Builds u h.cold p rel := fun _ _ edge => .edge (.inl edge)
  have valid : Consistent (ordered (program sch) base) X₀ :=
    extend (_root_.W2.Stream.spans u.bytes h.cold p) (fun _ _ e => gen _ _ e)
      (FieldOrder.covers u h.cold p gen) (fun a b => .join a b)
      (fun i cycle => top.running.exactRun.full.valid.causeIrrefl i (grow cycle))
  have run := running fixed0 (FieldOrder.self u h.cold p) valid
  refine ⟨⟨run,fun i j e f a b edge => top.forward i j e f a b (grow edge),?_⟩,
    fun _ _ _ _ a b => spliced_iff (fixed0.images p) good.lower good.trans a b,?_⟩
  · intro t hit
    apply (run.calendar t).mpr
    have safe := (top.running.calendar t).mp (top.clocks t hit)
    exact fun i j a b edge => safe i j a b (grow edge)
  intro Y q obs0 x y path
  change Chain rel x y at path
  have ok := q.running.exactRun.full.valid
  induction path with
  | edge edge =>
    rcases edge with key|⟨e,f,a,b,ef⟩
    · exact ok.programOrderCausal key
    exact (obs0 _ _ e f a b).mpr ef
  | join _ _ a b => exact ok.causeTrans a b

theorem spectrum_iff (fixed0 : OnGraph z) :
    (∃ X, Joint z p C X ∧ Realizes z p M X) ↔ Admissible z p C M :=
  ⟨fun ⟨_,q,rep⟩ => admissible fixed0 q rep,
    fun good => ⟨_,(concrete fixed0 good).1,(concrete fixed0 good).2.1⟩⟩

theorem fullDevice_iff (fixed0 : OnGraph z) :
    (∃ X, Joint z p C X ∧ Realizes z p z.source.g.x.cause X) ↔
      (∀ t, C t → ByRead p t) ∧
      ∀ i j e f, Image p z.source i e → Image p z.source j f → z.source.g.x.cause e f → cap C i j := by
  rw [spectrum_iff fixed0]
  refine ⟨fun law => ⟨law.deadlines,fun i j e f a b edge => (law.upper i j e f a b edge).2⟩,?_⟩
  rintro ⟨bound,safe⟩
  exact ⟨bound,fun _ _ _ _ a b path => chainDevice done (fixed0.images p) fixed0.apart a b path,
    fun _ _ _ _ _ _ a b => z.source.g.ok.causeTrans a b,
    fun i j e f a b edge => ⟨edge,safe i j e f a b edge⟩⟩

theorem unrestricted (fixed0 : OnGraph z) (p : Posting v) :
    let C := fun _ : Issue v → Nat => False
    let Y := greatest z p C
    Joint z p C Y ∧ Realizes z p z.source.g.x.cause Y := by
  intro C Y
  have bound : ∀ t, C t → ByRead p t := fun _ hit => False.elim hit
  refine ⟨greatestJoint fixed0 bound,?_⟩
  intro i j e f a b
  exact (greatest_iff fixed0 bound a b).trans
    ⟨And.left,fun edge => ⟨edge,fun _ hit => False.elim hit⟩⟩

#assert_proof_axioms admissible
#assert_proof_axioms concrete
#assert_proof_axioms spectrum_iff
#assert_proof_axioms fullDevice_iff
#assert_proof_axioms unrestricted
#print axioms spectrum_iff
#print axioms fullDevice_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
