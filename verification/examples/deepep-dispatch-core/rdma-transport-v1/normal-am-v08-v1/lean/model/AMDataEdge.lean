import AMSameData
import AMCutNeeded

/-! Full active RF, values and coherence, plus Results. For this
observation a first-generation, unselected supply is not individually
mandatory. The whole set of mandatory edges must still order every
same-cell pair of writers to be sufficient by itself. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program execution)
open _root_.W2.Stream (Event Posting)
open Reuse (dropPair)
set_option maxRecDepth 65536
set_option maxHeartbeats 19000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "old" => flow u cold p

def DataResults (R : Event p → Event p → Prop) :=
  ∀ X, Consistent (ordered (program sch) R) X →
    SameData sch X ∧ Results u cold p R X

def DataEdge (i j : Event p) :=
  ServedEdge p i j ∨
    (basis (program sch) i j ∧ ((sch).access j = .write ∨
      (sch).access j = .read ∧ (Used p j ∨ ∃ w, Older sch j w)))

theorem localData (h : LocalRun u cold R X) : SameData sch X :=
  ⟨fun r rd => ⟨(h.reads r rd).source,(h.reads r rd).loaded⟩,h.coherence⟩

theorem localToData
    (h : ∀ Y, Consistent (ordered (program sch) R) Y →
      LocalRun u cold R Y ∧ Results u cold p R Y) : DataResults u cold p R :=
  fun Y ok => ⟨localData u cold p (h Y ok).1,(h Y ok).2⟩

theorem dataToBoth (h : DataResults u cold p R) : Both u cold p R :=
  fun Y ok => ⟨(h Y ok).2,(h Y ok).1.cuts (_root_.W2.Stream.spans u.bytes cold p) ok⟩

theorem dataSub : ∀ i j, DataEdge u cold p i j → old i j :=
  fun _ _ h => h.elim (fun d => .inr (parent p d.1)) (fun key => .inl key.1.1)

theorem data_iff (sub : ∀ i j, R i j → old i j) :
    DataResults u cold p R ↔ OrderedWrites sch R ∧ ∀ i j, DataEdge u cold p i j → R i j := by
  have span := _root_.W2.Stream.spans u.bytes cold p
  have rank := trace_ranked u.bytes cold p
  have time := Deps.chronological u cold p sub
  constructor
  · intro all
    have data := (sameData_iff span rank time).mp (fun Y ok => (all Y ok).1)
    have results := (universalResults u cold p sub).mp (fun Y ok => (all Y ok).2)
    refine ⟨byWriters data.1,?_⟩
    rintro i j (d|⟨key,need⟩)
    · exact results.2 i j d
    apply Deps.localDirect u cold p key R sub
    rcases need with wr|⟨rd,test⟩
    · exact data.1 i j key.1 wr
    rw [(basis_source span rd).mp key]
    exact test.elim (fun used => (results.1 j used).source) (data.2 j rd)
  rintro ⟨writers,keep⟩
  have reach : ToWrites sch R := (toWrites_iff rank).mpr
    ⟨writers,fun i j key wr => .edge (keep i j (.inr ⟨key,.inl wr⟩))⟩
  have supply (r) (rd : (sch).access r = .read) (need : Used p r ∨ ∃ w, Older sch r w) :
      Chain R ((sch).fromWrite r) r :=
    .edge (keep _ _ (.inr ⟨(basis_source span rd).mpr rfl,.inr ⟨rd,need⟩⟩))
  have exact0 := (sameData_iff span rank time).mpr
    ⟨reach,fun r rd h => supply r rd (.inr h)⟩
  have results := (universalResults u cold p sub).mpr
    ⟨fun r h => writersAndSupply span reach (usedRead u cold p h)
      (supply r (usedRead u cold p h) (.inl h)),fun i j d => keep i j (.inl d)⟩
  exact fun Y ok => ⟨exact0 Y ok,results Y ok⟩

theorem singleData_iff (a b : Event p) :
    DataResults u cold p (dropPair old a b) ↔ ¬ DataEdge u cold p a b := by
  have sub : ∀ i j, dropPair old a b i j → old i j := fun _ _ h => h.1
  rw [data_iff u cold p sub]
  constructor
  · exact fun guard hit => (guard.2 a b hit).2 rfl rfl
  intro absent
  have loc : ∀ i j, (execution sch).coherence i j → localOrder (program sch) i j :=
    fun _ _ h => ⟨h.2.2.2,h.2.2.1,.inl ⟨h.1,.inr h.2.1⟩⟩
  have paths := (localDrop u cold p (execution sch).coherence loc a b).mpr (fun bad =>
    absent (.inr ⟨bad.1,.inl bad.2.2.1⟩))
  refine ⟨fun i j wi wj same time => paths i j ⟨wi,wj,same,time⟩,?_⟩
  intro i j hit
  refine ⟨dataSub u cold p i j hit,?_⟩
  intro left right
  subst i j
  exact absent hit

theorem dataMandatory_iff (a b : Event p) :
    DataEdge u cold p a b ↔ ∀ R : Event p → Event p → Prop,
      (∀ i j, R i j → old i j) → DataResults u cold p R → R a b := by
  constructor
  · exact fun h _ sub good => ((data_iff u cold p sub).mp good).2 a b h
  intro forced
  apply Classical.byContradiction
  intro absent
  have hit := forced (dropPair old a b) (fun _ _ h => h.1) ((singleData_iff u cold p a b).mpr absent)
  exact hit.2 rfl rfl

theorem leastData_iff :
    (∃ R : Event p → Event p → Prop,
      (∀ i j, R i j → old i j) ∧ DataResults u cold p R ∧
      ∀ T : Event p → Event p → Prop, (∀ i j, T i j → old i j) →
        DataResults u cold p T → ∀ i j, R i j → T i j) ↔
    OrderedWrites sch (DataEdge u cold p) := by
  constructor
  · rintro ⟨R,sub,law,least0⟩ i j wi wj same time
    have path := ((data_iff u cold p sub).mp law).1 i j wi wj same time
    exact path.enlarge (fun x y h => (dataMandatory_iff u cold p x y).mpr
      (fun T inc good => least0 T inc good x y h))
  intro writers
  exact ⟨_,dataSub u cold p,(data_iff u cold p (dataSub u cold p)).mpr ⟨writers,fun _ _ h => h⟩,
    fun _ sub good => ((data_iff u cold p sub).mp good).2⟩

#assert_proof_axioms localData
#assert_proof_axioms localToData
#assert_proof_axioms dataToBoth
#assert_proof_axioms dataSub
#assert_proof_axioms data_iff
#assert_proof_axioms singleData_iff
#assert_proof_axioms dataMandatory_iff
#assert_proof_axioms leastData_iff
#print axioms data_iff
#print axioms leastData_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
