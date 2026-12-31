import AMDataCover

/-! All inclusion-minimal sufficient subrelations of flow. Retain
exactly the mandatory edges and select one target for each uncovered
first overwrite. Different selections at a real gap give incomparable
minimal relations, with no claim about optimizing a numerical cost. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open EveningC.SerialCut (program)
open _root_.W2.Open (Intervals)
open _root_.W2.Stream (Event Posting)
open Reuse (dropPair)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

section
variable {E A : Type} {s : EveningC.SerialCut.Schedule E A} {R : E → E → Prop}
    {i j k : E}

def ChoiceAt (s : EveningC.SerialCut.Schedule E A) (i j z : E) :=
  z = j ∨ MidRead s i j z

theorem repair_iff : Repair s R i j ↔ ∃ z, ChoiceAt s i j z ∧ R i z := by
  constructor
  · rintro (direct|⟨r,m,edge⟩)
    · exact ⟨j,.inl rfl,direct⟩
    exact ⟨r,.inr m,edge⟩
  rintro ⟨z,(rfl|m),edge⟩
  · exact .inl edge
  exact .inr ⟨z,m,edge⟩

theorem NextWriter.unique (x : NextWriter s i j) (y : NextWriter s i k) (span : Intervals s) :
    j = k := by
  apply Classical.byContradiction
  intro ne
  rcases span.ordered j k x.last y.last (x.same.symm.trans y.same) ne with first|second
  · exact y.adjacent ⟨j,x.last,x.same,x.time,first⟩
  exact x.adjacent ⟨k,y.last,y.same,y.time,second⟩
end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {f : Event p → Event p → Event p} {i j z : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "keys" => DataEdge u cold p
local notation "gap" => FirstGap sch (Used p)
local notation "old" => flow u cold p

def Selects (f : Event p → Event p → Event p) :=
  ∀ i j, gap i j → ChoiceAt sch i j (f i j)

def completedOrder (f : Event p → Event p → Event p) (i z : Event p) :=
  keys i z ∨ ∃ j, gap i j ∧ f i j = z

def InclusionMinimal (R : Event p → Event p → Prop) :=
  (∀ i j, R i j → old i j) ∧ DataResults u cold p R ∧
  ∀ T : Event p → Event p → Prop, (∀ i j, T i j → R i j) →
    DataResults u cold p T → ∀ i j, R i j → T i j

theorem completedSub (pick : Selects u cold p f) :
    ∀ i j, completedOrder u cold p f i j → old i j := by
  rintro i z (key|⟨j,g,rfl⟩)
  · exact dataSub u cold p i z key
  rcases pick i j g with eq|mid
  · rw [eq]
    exact .inl ⟨g.pair.time,g.pair.same,.inl ⟨g.pair.first,.inr g.pair.last⟩⟩
  exact .inl (g.pair.incoming mid).1

theorem completedGood (pick : Selects u cold p f) :
    DataResults u cold p (completedOrder u cold p f) := by
  apply (cover_iff u cold p (completedSub u cold p pick)).mpr
  exact ⟨fun _ _ h => .inl h,fun a b h =>
    repair_iff.mpr ⟨f a b,pick a b h,.inr ⟨b,h,rfl⟩⟩⟩

theorem onlyChoice (g : gap i j) (choice : ChoiceAt sch i j z)
    (edge : completedOrder u cold p f i z) : z = f i j := by
  rcases edge with key|⟨k,h,eq⟩
  · exact (gapUnfilled u cold p g (repair_iff.mpr ⟨z,choice,key⟩)).elim
  have id := h.pair.unique g.pair (_root_.W2.Stream.spans u.bytes cold p)
  rw [id] at eq
  exact eq.symm

theorem completedMinimal (pick : Selects u cold p f) :
    InclusionMinimal u cold p (completedOrder u cold p f) := by
  have sub := completedSub u cold p pick
  refine ⟨sub,completedGood u cold p pick,?_⟩
  intro T inc good
  have law := (cover_iff u cold p (R := T) (fun x y h => sub x y (inc x y h))).mp good
  rintro x y (key|⟨b,g,rfl⟩)
  · exact law.1 x y key
  obtain ⟨target,choice,edge⟩ := repair_iff.mp (law.2 x b g)
  rw [← onlyChoice u cold p g choice (inc _ _ edge)]
  exact edge

theorem containsSelection (sub : ∀ i j, R i j → old i j) (good : DataResults u cold p R) :
    ∃ f, Selects u cold p f ∧ ∀ i j, completedOrder u cold p f i j → R i j := by
  have law := (cover_iff u cold p sub).mp good
  have choice (x y : Event p) : ∃ z, gap x y → ChoiceAt sch x y z ∧ R x z := by
    by_cases missing : gap x y
    · obtain ⟨target,test,edge⟩ := repair_iff.mp (law.2 x y missing)
      exact ⟨target,fun _ => ⟨test,edge⟩⟩
    exact ⟨y,fun h => (missing h).elim⟩
  let selected (x y : Event p) := (choice x y).choose
  refine ⟨selected,fun x y g => ((choice x y).choose_spec g).1,?_⟩
  rintro x y (key|⟨b,g,rfl⟩)
  · exact law.1 x y key
  exact ((choice x b).choose_spec g).2

theorem minimalData_iff :
    InclusionMinimal u cold p R ↔ ∃ f, Selects u cold p f ∧ R = completedOrder u cold p f := by
  constructor
  · rintro ⟨sub,good,minimal⟩
    obtain ⟨chosen,law,inc⟩ := containsSelection u cold p sub good
    have rev := minimal _ inc (completedGood u cold p law)
    refine ⟨chosen,law,?_⟩
    funext x y
    exact propext ⟨rev x y,inc x y⟩
  rintro ⟨chosen,law,rfl⟩
  exact completedMinimal u cold p law

theorem directMinimal :
    InclusionMinimal u cold p (completedOrder u cold p (fun _ b => b)) :=
  completedMinimal u cold p (f := fun _ b => b) (fun _ _ _ => .inl rfl)

theorem incomparable (g : gap i j) :
    ∃ S T : Event p → Event p → Prop,
      InclusionMinimal u cold p S ∧ InclusionMinimal u cold p T ∧
      ¬ (∀ x y, S x y → T x y) ∧ ¬ (∀ x y, T x y → S x y) := by
  let S := completedOrder u cold p (fun _ b => b)
  have first := directMinimal u cold p
  have present : S i j := .inr ⟨j,g,rfl⟩
  have free : ¬ keys i j := fun h => gapUnfilled u cold p g (.inl h)
  have other := (singleData_iff u cold p i j).mpr free
  obtain ⟨chosen,pick,inc⟩ := containsSelection u cold p (R := dropPair old i j)
    (fun _ _ h => h.1) other
  let T := completedOrder u cold p chosen
  have second := completedMinimal u cold p pick
  have notSub : ¬ (∀ x y, S x y → T x y) :=
    fun incl => (inc i j (incl i j present)).2 rfl rfl
  exact ⟨S,T,first,second,notSub,fun incl => notSub (first.2.2 T incl second.2.1)⟩

#assert_proof_axioms repair_iff
#assert_proof_axioms NextWriter.unique
#assert_proof_axioms completedSub
#assert_proof_axioms completedGood
#assert_proof_axioms onlyChoice
#assert_proof_axioms completedMinimal
#assert_proof_axioms containsSelection
#assert_proof_axioms minimalData_iff
#assert_proof_axioms directMinimal
#assert_proof_axioms incomparable
#print axioms minimalData_iff
#print axioms incomparable
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
