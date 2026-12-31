import EVMixExtra
import AMJoinRecorded

/-! An inspection has no extra incoming path before its own writer.
The proof uses the fixed least execution in Recorded. Arbitrary Whole
extensions alone need not satisfy this factorization. -/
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

def anchor {A C : Type} (H : C → A) : A ⊕ C → A ⊕ C
  | .inl a => .inl a
  | .inr x => .inl (H x)

section General
variable {z : Supplied u fit h done} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {i j : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "dataP" => added z p (Join.guarded u h.cold p n) H

private theorem finalInChain {A : Type} {R : A → A → Prop} {w t : A}
    (last : ∀ i, R i t → i = w) (i : A) (path : Chain R i t) :
    i = w ∨ Chain R i w := by
  rcases path.last with e|⟨j,prev,e⟩
  · exact .inl (last i e)
  exact .inr ((last j e) ▸ prev)

/-- Factor the right endpoint before specializing either execution. -/
private theorem finalInMixed {L D0 : Type} {X : Execution L Nat} {V : Execution D0 Nat}
    {R : L → D0 → Prop} {N : L → Prop} {w : L} {f : D0}
    (same : Join.Order X V R)
    (tr : ∀ {a b c}, V.cause a b → V.cause b c → V.cause a c)
    (src : R w f) (absent : ¬ N w) (x : Subtype N)
    (stop : ∀ i, X.cause i x.val → i = w ∨ X.cause i w)
    (a : Join.Side D0 N) (path : Join.mixed X V R N a (.inr x)) :
    a = .inl f ∨ Join.mixed X V R N a (.inl f) := by
  cases a with
  | inr y =>
    rcases stop y.val path with eq|prev
    · exact (absent (eq ▸ y.property)).elim
    exact .inr ⟨w,f,src,prev,.inl rfl⟩
  | inl e =>
    obtain ⟨i,b,hit,pre,edge⟩ := path
    have tail : b = f ∨ V.cause b f :=
      (stop i edge).imp (same.unique i w b f hit src).mp (same.exact i w b f hit src).mp
    rcases pre with rfl|before
    · exact tail.imp (congrArg Sum.inl) id
    rcases tail with rfl|after
    · exact .inr before
    exact .inr (tr before after)

private theorem targetPort (dec : Decision p n i j) :
    ∃ a : Channel.Port v n, a.rd p = j := by
  cases dec with
  | copy y f => exact ⟨⟨_,y,.data (.rdma f)⟩,rfl⟩

private theorem sole (fixed0 : OnGraph z) (ins : Inspects j) (edge : closure z p i j) :
    i = (sch).fromWrite j := by
  have none (sent : Sends p z.source i j) : False := by
    obtain ⟨_,e,_,hit,_⟩ := sent
    exact (((fixed0.images p).domain j).mp ⟨e,hit⟩).2 ins
  have read := Channel.inspections (n := n) h.cold p u j ins
  rcases edge with ((adj|dep)|dec)|sent
  · exact (basis_source (i := i) (j := j) (_root_.W2.Stream.spans u.bytes h.cold p) read.1).mp adj
  · exact (none (Channel.selected z.source h.cold done dep)).elim
  · obtain ⟨a,hit⟩ := targetPort dec
    exact (read.2 a hit).elim
  exact (none sent).elim

local notation "chosen0" => Join.witness z p
local notation "union0" => combined z p (Join.witness z p) H

private theorem upper (fixed0 : OnGraph z) (g : Recorded z p H Y) :
    ∀ a b, Y.cause a b → (union0).cause a b :=
  (g.lower chosen0 union0 g.run (Join.whole fixed0 g.binds g.run g.actual.required)).2.1

theorem intoCheck (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (a : Carrier z p) (x : Checks p) (path : Y.cause a (.inr x)) :
    a = .inl (H x) ∨ Y.cause a (.inl (H x)) := by
  let w := (sch).fromWrite x.val
  have src : Channel.Image p z.source w (H x) := g.binds x
  have absent : ¬ Inspects w := (((fixed0.images p).domain w).mp ⟨H x,src⟩).2
  have same : Join.Order chosen0 z.source.g.x (Channel.Image p z.source) :=
    ⟨g.actual.required,fun i j e f => (fixed0.images p).exactPair i e j f⟩
  have stop : ∀ i, (chosen0).cause i x.val → i = w ∨ (chosen0).cause i w :=
    finalInChain (R := closure z p) (w := w) (t := x.val)
      (fun _ e => sole fixed0 x.property e)
  have res := finalInMixed (N := Inspects (p := p)) same z.source.g.ok.causeTrans src absent x stop a
    (upper fixed0 g a (.inr x) path)
  exact res.imp id (lowerUnion (a := a) (b := .inl (H x)) g.run g.actual)

theorem projection (fixed0 : OnGraph z) (g : Recorded z p H Y) :
    Projection dataP Y (anchor H) := by
  constructor
  · rintro (e|x)
    · exact .inl rfl
    exact .inr ⟨rfl,(checkRead g.actual fixed0 g.binds g.run x).source⟩
  rintro a (b|x) path
  · exact .inr path
  exact intoCheck fixed0 g a x path

theorem anchorBefore (fixed0 : OnGraph z) (g : Recorded z p H Y)
    {a b : Carrier z p} (path : Y.cause a b) : Y.cause (anchor H a) b := by
  cases a with
  | inl => exact path
  | inr x => exact g.actual.valid.causeTrans (checkRead g.actual fixed0 g.binds g.run x).earlier path

variable {C D0 : Type} {Q : Program C D0 Nat} {Z : Execution C Nat}
    {L : Carrier z p → C → Prop} {R : C → Carrier z p → Prop} {V : Nat → C → Prop}

theorem attached (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (right : Consistent Q Z)
    (ctrl : ∀ a b, Z.cause a b ↔ Q.access b = .read ∧ Z.readsFrom b = a)
    (backRight : ∀ k, Backed Q Z (V k))
    (rfEarly : ∀ r, Q.access r = .read → ∃ k, V k (Z.readsFrom r) ∧ ¬ V k r)
    (coEarly : ∀ a b, Z.coherence a b → ∃ k, V k a ∧ ¬ V k b)
    (publish : ∀ a w, L a w → Q.access w = .write ∧ ∀ k, V k w → Live z p k a)
    (observe : ∀ r b, R r b → Q.access r = .read ∧ ∀ k, Live z p k b → V k r)
    (returns : ∀ a w r b, L a w → Z.readsFrom r = w → R r b → Y.cause (anchor H a) b) :
    Extra dataP Y Q Z L R (Live z p) V (anchor H) :=
  projected g.actual.valid g.past
    (fun k => (exactRestriction g.actual.valid).mp (g.actual.restriction k))
    (projection fixed0 g) right ctrl backRight rfEarly coEarly publish observe returns

#assert_proof_axioms intoCheck
#assert_proof_axioms projection
#assert_proof_axioms anchorBefore
#assert_proof_axioms attached
#print axioms attached
end General

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
