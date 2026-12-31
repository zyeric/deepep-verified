import AMFirstSource
import AMReplicaSource

/-! RF identity, actual values and coherence, without a supply-cause
field in the observation. All writer pairs and all read-to-write pairs
must be ordered. A first-generation supply may remain unordered. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program execution prior)
open _root_.W2.Open (Intervals)
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {R : E → E → Prop} {X : Execution E Nat}

structure SameData (s : EveningC.SerialCut.Schedule E A) (X : Execution E Nat) : Prop where
  reads : ∀ r, s.access r = .read →
    X.readsFrom r = s.fromWrite r ∧ X.readValue r = s.value (s.fromWrite r)
  coherence : X.coherence = (execution s).coherence

def ToWrites (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) :=
  ∀ i j, localOrder (program s) i j → s.access j = .write → Chain R i j

def OrderedWrites (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) :=
  ∀ i j, s.access i = .write → s.access j = .write → s.addr i = s.addr j →
    prior s i j → Chain R i j

def DataOrder (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) :=
  ToWrites s R ∧ ∀ r, s.access r = .read → (∃ w, Older s r w) → Chain R (s.fromWrite r) r

theorem byWriters (reach : ToWrites s R) : OrderedWrites s R :=
  fun i j wi wj loc time => reach i j ⟨time,loc,.inl ⟨wi,.inr wj⟩⟩ wj

theorem writersAndSupply (span : Intervals s) (reach : ToWrites s R)
    {r : E} (rd : s.access r = .read) (supply : Chain R (s.fromWrite r) r) :
    ReadGuard s R r := by
  have hit := span.spans r rd
  exact ⟨supply,fun w wr loc time =>
    byWriters reach w _ wr hit.writer (loc.trans hit.alias.symm) time,
    fun w wr loc time => reach r w ⟨time,loc.symm,.inr ⟨rd,wr⟩⟩ wr⟩

theorem sameData_iff (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) :
    (∀ Y, Consistent (ordered (program s) R) Y → SameData s Y) ↔ DataOrder s R := by
  constructor
  · intro all
    have sources (r) (rd : s.access r = .read) : OnlyRF s R r :=
      fun Y ok => ((all Y ok).reads r rd).1
    refine ⟨?_,fun r rd h => oldForcesSupply span rank sub rd h (sources r rd)⟩
    intro i j edge wr
    rcases edge.2.2 with ⟨wi,_⟩|⟨rd,_⟩
    · apply (WriterOrder.coherence_iff span rank sub wi wr edge.2.1).mp
      intro Y ok
      rw [(all Y ok).coherence]
      exact ⟨wi,wr,edge.2.1,edge.1⟩
    exact ((onlyRF_iff span rank sub rd).mp (sources i rd)).1 j wr edge.2.1.symm edge.1
  rintro ⟨reach,source⟩ Y ok
  refine ⟨?_,fixedOrder span ok (fun i j e wr => (reach i j e wr).causal ok)⟩
  intro r rd
  have law : OnlyRF s R r := (onlyRF_iff span rank sub rd).mpr
    ⟨fun w wr eq time => reach r w ⟨time,eq.symm,.inr ⟨rd,wr⟩⟩ wr,
      fun h => writersAndSupply span reach rd (source r rd h)⟩
  have left := law Y ok
  have right := ok.valueAgreement (r := r) rd
  rw [left] at right
  exact ⟨left,right⟩

theorem SameData.cuts (same : SameData s X) (span : Intervals s)
    (ok : Consistent (ordered (program s) R) X) : ∀ k, Valid s R X k := by
  intro k
  apply (_root_.W2.Mask.exactRestriction ok).mpr
  intro r live rd
  rw [(same.reads r rd).1]
  exact (_root_.W2.Mask.exactRestriction span.consistent).mp
    (_root_.W2.Stream.restriction span k) r live rd

theorem toWrites_iff (rank : Ranked (program s)) :
    ToWrites s R ↔ OrderedWrites s R ∧
      ∀ i j, basis (program s) i j → s.access j = .write → Chain R i j := by
  refine ⟨fun reach => ⟨byWriters reach,fun i j h wr => reach i j h.1 wr⟩,?_⟩
  rintro ⟨ww,keys⟩ i j loc wr
  rcases loc.2.2 with ⟨wi,_⟩ | ⟨ri,_⟩
  · exact ww i j wi wr loc.2.1 loc.1
  have path := basis_closes (Clocked.serial s) rank i j loc
  rcases path.head with edge | ⟨k,head,tail⟩
  · exact keys i j edge wr
  have wk : s.access k = .write := read_left ri head.1
  have last := tail.bounds (Clocked.serial s) (fun _ _ h => h.1)
  exact .join (keys i k head wk) (ww k j wk wr last.2 last.1)

#assert_proof_axioms byWriters
#assert_proof_axioms writersAndSupply
#assert_proof_axioms sameData_iff
#assert_proof_axioms SameData.cuts
#assert_proof_axioms toWrites_iff
#print axioms sameData_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
