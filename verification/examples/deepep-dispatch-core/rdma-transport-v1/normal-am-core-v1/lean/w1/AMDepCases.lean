import AMRequired

/-! Five single-edge negative controls and one removable shortcut.
The missing cause rules out the specified path at every cut that has
seen the completed ticket. All negative controls use the same RF,
read values and coherence as the reference execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open CommVerify.EventGraph (Consistent)
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Ended load fill pull deposit take store stage emit byCut)
open Reuse (dropPair)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {i j : Event p}
    {e : Ended v} {t : Use} {w : XWord} {f : F}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

structure Broken (R : Event p → Event p → Prop) (e : Ended v) (t : Use) (w : XWord)
    (f : F) (i j : Event p) : Prop extends Loss u cold p R i j where
  need : Need p e t w f i j
  path : ∀ k, e.last < k →
    ¬ Path u p (maskP (ordered (program sch) (dropPair R i j)) (byCut sch k))
      (maskX (least sch (dropPair R i j)) (byCut sch k)) e t w f
  all : ¬ Paths u cold (dropPair R i j) (least sch (dropPair R i j))

structure Removable (R : Event p → Event p → Prop) (i j : Event p) : Prop where
  originally : R i j
  removed : ¬ dropPair R i j i j
  path : Chain (dropPair R i j) i j
  generated : Generates u cold p (dropPair R i j)
  same : ∀ X, Consistent (ordered (program sch) (dropPair R i j)) X ↔
    Consistent (ordered (program sch) (flow u cold p)) X
  cuts : ∀ k, SameOn u cold p (dropPair R i j) (byCut sch k)
  every : ∀ X, Consistent (ordered (program sch) (dropPair R i j)) X →
    LocalRun u cold (dropPair R i j) X ∧ Paths u cold (dropPair R i j) X
  actual : LocalRun u cold (dropPair R i j) (least sch (dropPair R i j)) ∧
    Paths u cold (dropPair R i j) (least sch (dropPair R i j)) ∧
    FamilyAt u cold (dropPair R i j) (least sch (dropPair R i j))

theorem broken (sub : ∀ i j, R i j → flow u cold p i j)
    (incl : ∀ i j, links u cold p i j → R i j) (need : Need p e t w f i j) :
    Broken u cold p R e t w f i j := by
  have key := needKey u cold p need
  have failure := loss u cold p sub incl key.1 key.2.2
  refine ⟨failure,need,?_,?_⟩
  · exact fun _ _ path => failure.missing (needCause u p need path).2.2
  exact fun paths => failure.missing (must u cold p paths ⟨e,t,w,f,need⟩)

theorem removable (sub : ∀ i j, R i j → flow u cold p i j)
    (incl : ∀ i j, links u cold p i j → R i j) (short : Shortcut p i j) :
    Removable u cold p R i j := by
  have init : Generates u cold p R := fun a b h => .edge (incl a b h)
  have smaller : ∀ x y, dropPair R i j x y → flow u cold p x y := fun x y h => sub x y h.1
  have g := (delete_iff u cold p sub init i j).mpr (fun h => h.2 short)
  have key : links u cold p i j := .inr (isDep p short)
  obtain ⟨run,data,family,_⟩ := leastRun u cold g (chronological u cold p smaller)
  exact ⟨incl i j key,fun h => h.2 rfl rfl,g i j key,g,
    (global_iff u cold p smaller).mpr ((minimal u cold p smaller).mp g),
    (allCuts_iff u cold p smaller).mpr g,fun _ ok => paths u cold g ok,run,data,family⟩

theorem deletionPaths (sub : ∀ i j, R i j → flow u cold p i j)
    (incl : ∀ i j, links u cold p i j → R i j) (dep : Depends p i j) :
    (∀ Y, Consistent (ordered (program sch) (dropPair R i j)) Y →
      Paths u cold (dropPair R i j) Y) ↔ ¬ Demand p i j := by
  have smaller : ∀ x y, dropPair R i j x y → flow u cold p x y := fun x y h => sub x y h.1
  have retain : ∀ a b, basis (program sch) a b → dropPair R i j a b := by
    intro a b key
    refine ⟨incl a b (.inl key),?_⟩
    intro x y
    subst a b
    exact (depActive u cold p dep).2.2 key.1.2.1
  rw [universalPaths u cold p smaller retain]
  constructor
  · exact fun all req => (all i j req).2 rfl rfl
  intro none a b req
  obtain ⟨e,t,w,f,edge⟩ := req
  refine ⟨incl a b (needKey u cold p edge).2.1,?_⟩
  intro x y
  subst a b
  exact none ⟨e,t,w,f,edge⟩

structure Tests (R : Event p → Event p → Prop) (e : Ended v) (t : Use) (w : XWord)
    (f : F) : Prop where
  input : Broken u cold p R e t w f (load p e.issue t.field) (fill p e.issue t.field)
  post : Broken u cold p R e t w f (pull p e.issue t.field) (deposit p (p.done e) t.field)
  save : Broken u cold p R e t w f (take p e (.x w)) (store p e w)
  arg : Broken u cold p R e t w f (stage p e w) (emit p e f)
  operand : NonX t → Broken u cold p R e t w f (take p e t) (emit p e f)
  shortcut : Removable u cold p R (take p e (.x w)) (emit p e f)

theorem tests (sub : ∀ i j, R i j → flow u cold p i j)
    (incl : ∀ i j, links u cold p i j → R i j)
    (e : Ended v) (t : Use) (w : XWord) (f : F) : Tests u cold p R e t w f :=
  ⟨broken u cold p sub incl .input,broken u cold p sub incl .post,
    broken u cold p sub incl .save,broken u cold p sub incl .arg,
    fun plain => broken u cold p sub incl (.operand plain),
    removable u cold p sub incl ⟨e,w,f,rfl,rfl⟩⟩

theorem both (e : Ended v) (t : Use) (w : XWord) (f : F) :
    Tests u cold p (links u cold p) e t w f ∧ Tests u cold p (flow u cold p) e t w f :=
  ⟨tests u cold p (linksFlow u cold p) (fun _ _ h => h) e t w f,
    tests u cold p (R := flow u cold p) (fun _ _ h => h) (linksFlow u cold p) e t w f⟩

#assert_proof_axioms broken
#assert_proof_axioms removable
#assert_proof_axioms deletionPaths
#assert_proof_axioms tests
#assert_proof_axioms both
#print axioms deletionPaths
#print axioms both
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
