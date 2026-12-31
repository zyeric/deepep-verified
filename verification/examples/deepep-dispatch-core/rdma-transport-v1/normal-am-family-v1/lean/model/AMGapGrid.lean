import AMGapCell

/-! The selection table is indexed by actual cells and fields only.
It describes every inclusion-minimal sufficient relation exactly once.
The same table can be instantiated at any posting or payload. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {x y z : Event p} {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "keys" => DataEdge u cold p
local notation "old" => flow u cold p

abbrev Grid (v : Pair.Trace B) := (a : GapCell v) → (f : F) → Modes a f

def gridOrder (table : Grid v) (x z : Event p) :=
  keys x z ∨ ∃ a : GapCell v, ∃ f : F,
    x = firstCell p a f ∧ z = targetCell cold p a f (table a f)

theorem gridSub (table : Grid v) : ∀ x z, gridOrder u cold p table x z → old x z := by
  rintro i j (edge|⟨a,f,rfl,rfl⟩)
  · exact dataSub u cold p i j edge
  have pair := (cellGap u cold p a f).pair
  rcases targetCellLaw u cold p a f (table a f) with eq|mid
  · rw [eq]
    exact .inl ⟨pair.time,pair.same,.inl ⟨pair.first,.inr pair.last⟩⟩
  exact .inl (pair.incoming mid).1

theorem gridSufficient (table : Grid v) : DataResults u cold p (gridOrder u cold p table) := by
  apply (cover_iff u cold p (gridSub u cold p table)).mpr
  refine ⟨fun _ _ key => .inl key,?_⟩
  intro i j h
  obtain ⟨a,f,rfl,rfl⟩ := (cell_iff u cold p).mp h
  exact repair_iff.mpr ⟨_,targetCellLaw u cold p a f (table a f),.inr ⟨a,f,rfl,rfl⟩⟩

theorem gridChoice (table : Grid v) (a : GapCell v) (f : F)
    (allowed : ChoiceAt sch (firstCell p a f) (nextCell p a f) z) :
    gridOrder u cold p table (firstCell p a f) z ↔ z = targetCell cold p a f (table a f) := by
  constructor
  · rintro (key|⟨b,g,eq,hit⟩)
    · exact (gapUnfilled u cold p (cellGap u cold p a f)
        (repair_iff.mpr ⟨z,allowed,key⟩)).elim
    obtain ⟨rfl,rfl⟩ := cellIdentity p eq
    exact hit
  exact fun eq => .inr ⟨a,f,rfl,eq⟩

theorem gridTarget (table : Grid v) (a : GapCell v) (f : F) (i : Modes a f) :
    gridOrder u cold p table (firstCell p a f) (targetCell cold p a f i) ↔ i = table a f := by
  rw [gridChoice u cold p table a f (targetCellLaw u cold p a f i)]
  exact ⟨targetCellInjective cold p a f,congrArg (targetCell cold p a f)⟩

theorem gridMinimal (table : Grid v) : InclusionMinimal u cold p (gridOrder u cold p table) := by
  refine ⟨gridSub u cold p table,gridSufficient u cold p table,?_⟩
  intro T inc good
  have law := (cover_iff u cold p (R := T)
    (fun i j e => gridSub u cold p table i j (inc i j e))).mp good
  rintro i z (key|⟨a,f,rfl,rfl⟩)
  · exact law.1 i z key
  obtain ⟨target,allowed,edge⟩ := repair_iff.mp (law.2 _ _ (cellGap u cold p a f))
  have same := (gridChoice u cold p table a f allowed).mp (inc _ _ edge)
  rw [← same]
  exact edge

theorem gridIncluded {left right : Grid v}
    (inc : ∀ i j, gridOrder u cold p left i j → gridOrder u cold p right i j) :
    left = right := by
  funext a f
  exact (gridTarget u cold p right a f (left a f)).mp (inc _ _ (.inr ⟨a,f,rfl,rfl⟩))

theorem gridApart (left right : Grid v) (ne : left ≠ right) :
    ¬ (∀ i j, gridOrder u cold p left i j → gridOrder u cold p right i j) ∧
    ¬ (∀ i j, gridOrder u cold p right i j → gridOrder u cold p left i j) :=
  ⟨fun inc => ne (gridIncluded u cold p inc),fun inc => ne (gridIncluded u cold p inc).symm⟩

theorem grid_iff :
    InclusionMinimal u cold p R ↔ ∃ table : Grid v, R = gridOrder u cold p table := by
  constructor
  · intro minimal
    obtain ⟨pick,valid,rfl⟩ := (minimalData_iff u cold p).mp minimal
    have entry (a : GapCell v) (f : F) :
        ∃ i, targetCell cold p a f i = pick (firstCell p a f) (nextCell p a f) :=
      (targetCell_iff u cold p a f).mp (valid _ _ (cellGap u cold p a f))
    let table : Grid v := fun a f => (entry a f).choose
    have same (a : GapCell v) (f : F) :
        targetCell cold p a f (table a f) = pick (firstCell p a f) (nextCell p a f) :=
      (entry a f).choose_spec
    refine ⟨table,?_⟩
    funext i z
    apply propext
    constructor
    · rintro (key|⟨j,g,eq⟩)
      · exact .inl key
      obtain ⟨a,f,rfl,rfl⟩ := (cell_iff u cold p).mp g
      exact .inr ⟨a,f,rfl,eq.symm.trans (same a f).symm⟩
    rintro (key|⟨a,f,rfl,eq⟩)
    · exact .inl key
    exact .inr ⟨nextCell p a f,cellGap u cold p a f,(same a f).symm.trans eq.symm⟩
  rintro ⟨table,rfl⟩
  exact gridMinimal u cold p table

theorem uniqueGrid_iff : InclusionMinimal u cold p R ↔
    ∃ table : Grid v, R = gridOrder u cold p table ∧
      ∀ other : Grid v, R = gridOrder u cold p other → other = table := by
  rw [grid_iff u cold p]
  constructor
  · rintro ⟨table,rfl⟩
    refine ⟨table,rfl,fun other eq => gridIncluded u cold p ?_⟩
    rw [eq]
    exact fun _ _ h => h
  rintro ⟨table,eq,_⟩
  exact ⟨table,eq⟩

#assert_proof_axioms gridSub
#assert_proof_axioms gridSufficient
#assert_proof_axioms gridChoice
#assert_proof_axioms gridTarget
#assert_proof_axioms gridMinimal
#assert_proof_axioms gridIncluded
#assert_proof_axioms gridApart
#assert_proof_axioms grid_iff
#assert_proof_axioms uniqueGrid_iff
#print axioms gridMinimal
#print axioms gridApart
#print axioms uniqueGrid_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
