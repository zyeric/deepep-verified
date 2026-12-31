import AMJoinRecorded

/-! A cut-local explanation of the chosen execution.  At a logical endpoint
    we keep the operation index and its actual carrier.  Native-only endpoints
    can include non-memory markers.  An input cause is never reclassified as
    a direct program edge or as a synchronization. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program)
open _root_.W2.Stream (Posting Event Issue)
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

def Input (z : Supplied u fit h done) (p : Posting v) : Carrier z p → Carrier z p → Prop
  | .inl e, .inl f => z.source.g.x.cause e f
  | _, _ => False

def Insert (z : Supplied u fit h done) (p : Posting v) (a b : Carrier z p) :=
  ∃ i j, Match z p i a ∧ Match z p j b ∧ Join.guarded u h.cold p n i j

def AtCut (z : Supplied u fit h done) (p : Posting v) (k : Nat) (a b : Carrier z p) :=
  Live z p k a ∧ Live z p k b ∧ (Insert z p a b ∨ Input z p a b)

def Sync {E A : Type} (P : Program E A Nat) (X : Execution E Nat) (a b : E) :=
  X.readsFrom b = a ∧ P.access b = .read ∧ P.release a ∧ P.acquire b ∧ P.scopeCompatible a b

def SameSync (z : Supplied u fit h done) (p : Posting v) : Carrier z p → Carrier z p → Prop
  | .inl e, .inl f => Sync z.source.g.p z.source.g.x e f
  | _, _ => False

end SourceOrder

open SourceOrder

structure SourceOrder (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop where
  direct : ∀ i j a b, Match z p i a → Match z p j b →
    ((added z p (Join.guarded u h.cold p n) H).programOrder a b ↔
      native z.source.g.p Inspects a b ∨ Join.guarded u h.cold p n i j)
  sync : ∀ a b, Sync (added z p (Join.guarded u h.cold p n) H) Y a b ↔ SameSync z p a b
  causes : ∀ k a b, Live z p k b → (Y.cause a b ↔ Chain (AtCut z p k) a b)

namespace SourceOrder
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

theorem directAt (fixed0 : OnGraph z) (H : Checks p → z.source.g.E)
    (left : Match z p i a) (right : Match z p j b) :
    (added z p guard0 H).programOrder a b ↔
      native z.source.g.p Inspects a b ∨ guard0 i j := by
  constructor
  · rintro (old|⟨x,y,l,r,ins⟩)
    · exact .inl old
    have ex : x = i := (identity fixed0 l left).mpr rfl
    have ey : y = j := (identity fixed0 r right).mpr rfl
    subst x y
    exact .inr ins
  rintro (old|ins)
  · exact .inl old
  exact .inr ⟨i,j,left,right,ins⟩

theorem syncAt (g : Join.Recorded z p H Y) (a b : Carrier z p) :
    Sync (added z p guard0 H) Y a b ↔ SameSync z p a b := by
  cases a with
  | inl e =>
    cases b with
    | inl f =>
      unfold Sync
      rw [(g.actual.physicalData f).1]
      exact ⟨fun hit => ⟨Sum.inl.inj hit.1,hit.2⟩,fun hit => ⟨congrArg Sum.inl hit.1,hit.2⟩⟩
    | inr y => exact ⟨fun hit => hit.2.2.2.1,fun hit => False.elim hit⟩
  | inr x =>
    cases b <;> exact ⟨fun hit => hit.2.2.1,fun hit => False.elim hit⟩

theorem prior (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (path : Chain (closure z p) i j) : Seen z p k j → Seen z p k i := by
  induction path with
  | edge edge0 =>
    rcases edge0 with ((base|check)|sent0)
    · exact Join.step fixed0 g.binds g.run base
    · exact beforeDecision fixed0 check
    exact Join.sent fixed0 sent0
  | join _ _ l r => exact fun last => l (r last)

theorem tracePath (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (path : Chain (closure z p) i j) (left : Match z p i a) (right : Match z p j b)
    (live : Live z p k b) : Chain (AtCut z p k) a b := by
  induction path generalizing a b with
  | @edge i j edge0 =>
    have ca : Y.cause a b :=
      (g.actual.logical i j a b left right).mp (Chain.edge edge0)
    refine .edge ⟨g.past k _ _ ca live,live,?_⟩
    rcases edge0 with red | ⟨e,f,l,r,input⟩
    · exact .inl ⟨i,j,left,right,red⟩
    have ea : a = .inl e := (identity fixed0 left (j := i) (b := .inl e) l).mp rfl
    have eb : b = .inl f := (identity fixed0 right (j := j) (b := .inl f) r).mp rfl
    subst a b
    exact .inr input
  | join _ tail l r =>
    obtain ⟨m,mid,earlier⟩ := prior fixed0 g (k := k) tail ⟨b,right,live⟩
    exact .join (l left mid earlier) (r mid right live)

theorem realizePath (g : Join.Recorded z p H Y) (path : Chain (AtCut z p k) a b) :
    Y.cause a b := by
  induction path with
  | @edge a b edge0 =>
    rcases edge0.2.2 with ins|given
    · exact g.actual.valid.programOrderCausal (.inr ins)
    cases a <;> cases b
    · exact (g.actual.physical _ _).mpr given
    all_goals exact False.elim given
  | join _ _ l r => exact g.actual.valid.causeTrans l r

/-- Native endpoints may have no logical image.  Minimality rules out
    spurious mixed edges.  Decompose them at the actual matched port. -/
theorem explain (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (live : Live z p k b) (ca : Y.cause a b) : Chain (AtCut z p k) a b := by
  have into := (g.lower _ _ g.run (whole fixed0 g.binds g.run g.actual.required)).2.1 a b ca
  have past0 := g.past k a b ca live
  cases a <;> cases b
  · exact .edge ⟨past0,live,.inr into⟩
  · rename_i e y
    obtain ⟨i,w,m,pre,path⟩ := into
    have tail := tracePath fixed0 g (i := i) (j := y.val) (a := .inl w)
      (b := .inr y) path m rfl live
    rcases pre with rfl|edge
    · exact tail
    have mid := g.past k _ _ (realizePath g tail) live
    exact .join (.edge ⟨past0,mid,.inr edge⟩) tail
  · rename_i x f
    obtain ⟨j,w,m,path,post⟩ := into
    rcases post with rfl |edge
    · exact tracePath fixed0 g (i := x.val) (j := j) path rfl m live
    have mid : Live z p k (.inl w) :=
      g.past k _ _ ((g.actual.physical _ _).mpr edge) live
    exact .join (tracePath fixed0 g (i := x.val) (j := j) (b := .inl w) path rfl m mid)
      (.edge ⟨mid,live,.inr edge⟩)
  rename_i x y
  exact tracePath fixed0 g (i := x.val) (j := y.val) into rfl rfl live

end SourceOrder

theorem sourceOrder (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) : SourceOrder z p H Y :=
  ⟨fun _ _ _ _ => SourceOrder.directAt fixed0 H,SourceOrder.syncAt g,
    fun _ _ _ live => ⟨SourceOrder.explain fixed0 g live,SourceOrder.realizePath g⟩⟩

#assert_proof_axioms SourceOrder.directAt
#assert_proof_axioms SourceOrder.syncAt
#assert_proof_axioms SourceOrder.prior
#assert_proof_axioms SourceOrder.tracePath
#assert_proof_axioms SourceOrder.realizePath
#assert_proof_axioms SourceOrder.explain
#assert_proof_axioms sourceOrder
#print axioms sourceOrder
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
