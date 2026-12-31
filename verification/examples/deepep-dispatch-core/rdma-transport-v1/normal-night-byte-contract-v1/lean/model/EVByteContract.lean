import EVBytePrefix
import EVNativeAlternatives

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 250000
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "visible0" => Definite.Joined model0 p (Exposed u fit h done)
local notation "live0" => Live model0 p
local notation "actor0" => Carrier model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "quiet0" => dormant u fit h done p
local notation "serial0" => serial u fit h done p

/-- The local rule is a strengthening. Even one real visit distinguishes
    the extension from every recorded execution on this native graph. -/
theorem strict {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    {d : D} (x : Visit v d n)
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) :
    (∃ i j, ((ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0)).cause i j ∧ ¬ Y.cause i j) ∧
    ¬ Join.Recorded model0 p H (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) := by
  obtain ⟨a,_,out,rd,_,_,_,_,gap⟩ := visitCompetition u fit h done x
  let r : actor0 := .inl a
  let w : actor0 := .inl ((model0).source.g.x.readsFrom a)
  have hit : ByteTighten.Local (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (Y.readsFrom r) r :=
    ByteTighten.commLocal (actual u fit h done fixed0 g) out (.readsFrom rd)
  have eq : Y.readsFrom r = w := (g.actual.physicalData a).1
  rw [eq] at hit
  have edge : ((ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0)).cause w r := .inl hit
  exact ⟨⟨w,r,edge,fun wrong => gap ((g.actual.physical _ _).mp wrong)⟩,
    fun wrong => gap ((wrong.actual.physical _ _).mp edge)⟩

/-- One carrier, one recording, one strengthened execution at every
    cut. The comparison execution can be independently chosen. -/
theorem allCuts {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) :
    Consistent (added model0 p (Join.guarded u h.cold p n) H) (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) ∧
    ((ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0)).readsFrom = Y.readsFrom ∧ ((ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0)).readValue = Y.readValue ∧
    ((ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0)).coherence = Y.coherence ∧
    ∀ k : Nat, Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) (cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k)) ∧ Rules u fit h done p H k (cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k)) ∧
      _root_.W2.Mask.Past (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) ∧ Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k))) (cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k))) ∧
      (∀ a, visible0 a → ((ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) a ↔ live0 k a)) ∧
      ∀ Z : Execution actor0 Nat, Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Z →
        ((∀ a b, ((cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k))).cause a b → Z.cause a b) ↔ Rules u fit h done p H k Z) ∧
        (Rules u fit h done p H k Z →
          Z.coherence = ((cutY Y (live0 k))).coherence ∧ ∀ r, ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).access r = .read →
            Z.readsFrom r = Y.readsFrom r ∧ Z.readValue r = Y.readValue r) := by
  refine ⟨ByteTighten.consistent (actual u fit h done fixed0 g),rfl,rfl,rfl,?_⟩
  intro k
  obtain ⟨ok,hard⟩ := witnessAt u fit h done fixed0 g k
  obtain ⟨past,valid,_,same,_⟩ := larger u fit h done fixed0 g k
  exact ⟨ok,hard,past,valid,same,fun _ good =>
    ⟨covers u fit h done fixed0 g good,recovery u fit h done fixed0 g good⟩⟩

#assert_proof_axioms strict
#assert_proof_axioms allCuts
#print axioms allCuts
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
