import EVSourcePacket
import EVSourceSemantics

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 2900000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceReads
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

open SourceOrder SourceVisit
open EveningC (Read readOf)
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
variable {Z : Execution (Carrier z p) Nat} {value : Nat}
    {d c d' c' : D} {s s' : S} {r r' : R} {l l' : Nat} {x y : Checks p}

/-- Every matched read has its own directly ordered RF source. Even
    the inspection-only events use this edge, not a putative acquire. -/
theorem directRead (g : Join.Recorded z p H Y) (m : Match z p i a)
    (rd : (code0).access a = .read) : (code0).programOrder (Y.readsFrom a) a := by
  have typed0 := (label guard0 H m).trans rd
  have src := (g.actual.data _ _ m typed0).2
  have step := (basis_source (_root_.W2.Stream.spans u.bytes h.cold p) typed0).mpr
    (g.run.exactRun.full.reads i typed0).source
  exact .inr ⟨_,i,src,m,.inl (.inl step)⟩

theorem onlyBasis (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (x : Checks p) (n : Nat) :
    Join.guarded u cold p n i x.val ↔ i = (_root_.W2.Stream.trace u.bytes cold p).fromWrite x.val := by
  have iff0 := basis_source (i := i) (_root_.W2.Stream.spans u.bytes cold p) (checkReads u cold x)
  refine ⟨?_,fun eq => .inl (.inl (iff0.mpr eq))⟩
  rintro ((base|extra)|dec)
  · exact iff0.mp base
  · obtain ⟨_,_,_,_,_,_,_,eq⟩ := x.property
    rw [eq] at extra
    cases extra
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := x.property
  rw [eq] at dec
  cases dec

theorem uniqueIncoming (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (x : Checks p) (a : Carrier z p) :
    ((code0).programOrder a (.inr x) ↔ a = .inl (H x)) ∧
    ¬ SourceOrder.Sync code0 Y a (.inr x) ∧ ¬ SourceOrder.Sync code0 Y (.inr x) a := by
  refine ⟨⟨?_,?_⟩,fun h => h.2.2.2.1,fun h => h.2.2.1⟩
  · rintro (native0|⟨i,j,l,r,ins⟩)
    · cases a <;> exact False.elim native0
    have e : j = x.val := r
    subst j
    have same := (onlyBasis u h.cold x n).mp ins
    subst i
    exact (identity fixed0 l (a := a) (b := .inl (H x)) (g.binds x)).mp rfl
  rintro rfl
  exact .inr ⟨_,_,g.binds x,rfl,(onlyBasis u h.cold x n).mpr rfl⟩

theorem sameGeneration (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (left : CheckKey x d c s r l) (right : CheckKey y d' c' s' r' l') :
    Y.readsFrom (.inr x) = Y.readsFrom (.inr y) ↔
      (code0).address (.inr x) = (code0).address (.inr y) ∧ l/4 = l'/4 := by
  rw [checkRF_iff g.actual fixed0 g.binds g.run left right,checkAddress_iff g.binds g.run left right]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  rintro ⟨⟨rfl,rfl,rfl,modEq⟩,epochEq⟩
  exact ⟨rfl,rfl,rfl,by omega⟩

theorem reuse (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (left : CheckKey x d c s r l) (right : CheckKey y d c s r' l')
    (addr : (code0).address (.inr x) = (code0).address (.inr y)) :
    (Y.coherence (.inl (H x)) (.inl (H y)) ↔ l/4 < l'/4) ∧
    (Y.cause (.inr x) (.inl (H y)) ↔ l/4 < l'/4) := by
  have slot := ((checkAddress_iff g.binds g.run left right).mp addr).2.2.2
  have cmp : l < l' ↔ l/4 < l'/4 := by omega
  exact ⟨(maskCo_iff g.actual fixed0 g.binds g.run left right slot).trans cmp,
    (beforeReuse_iff g.actual fixed0 g.binds g.run left right slot).trans cmp⟩

theorem recovers (g : Join.Recorded z p H Y) (ok : Consistent code0 Z)
    (rf : Z.readsFrom = Y.readsFrom) (m : Match z p i a)
    (record : Read code0 Y a b value) : Read code0 Z a b value := by
  have po := directRead g m record.read
  rw [record.source] at po
  have src := (congrFun rf a).trans record.source
  exact readOf ok record.read (ok.programOrderCausal po) src
    ((ok.valueAgreement record.read).trans ((congrArg (code0).writeValue src).trans record.stored))

#assert_proof_axioms directRead
#assert_proof_axioms onlyBasis
#assert_proof_axioms uniqueIncoming
#assert_proof_axioms sameGeneration
#assert_proof_axioms reuse
#assert_proof_axioms recovers
#print axioms uniqueIncoming
end SourceReads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
