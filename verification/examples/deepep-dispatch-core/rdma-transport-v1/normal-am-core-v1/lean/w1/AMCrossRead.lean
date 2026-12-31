import AMFieldCommon
import AMFieldReach
import AMNoSerial

/-! Distinct component reads on one copy. All proposed deposit clocks
leave their control stamps tied. The least field execution orders them
neither way. A second execution orders the buffer read before the
landing read while preserving the data and every maximal calendar. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.DeepEP.Normal (F XWord)
open CommVerify.EventGraph (Access Consistent Execution)
open EveningC.SerialCut (Schedule program execution)
open _root_.W2.Stream (Issue Posting Event active load pull byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
local notation "maskX" => _root_.W2.Mask.execution

private theorem tiedCut {E A : Type} (s : EveningC.SerialCut.Schedule E A) {X : Execution E Nat}
    {a b : E} {n : Nat} (back : X.cause b a) (left : active s a) (right : active s b)
    (ta : stamp s a = n) (tb : stamp s b = n) (k : Nat) :
    (maskX X (byCut s k)).cause b a ↔ n < k := by
  constructor
  · intro edge
    rw [← ta]
    exact (inside left).mp edge.2.1
  intro seen
  exact ⟨(inside right).mpr (tb.symm ▸ seen),(inside left).mpr (ta.symm ▸ seen),back⟩

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "trial" => raw u.bytes cold p
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "chosen" => steps u cold p
local notation "wide" => MaxWindow u cold p
local notation "thin" => twoFields u cold p
local notation "minX" => least base thin

/-- Strict stamp comparisons cannot create a path between different
x-words when the endpoints tie on every clock in the family. -/
theorem noMixedX {a b : Event p} {x y : XWord}
    (lx : label ((base).addr a) = .x x) (ly : label ((base).addr b) = .x y)
    (tied : ∀ tick, wide tick → stamp (trial tick) a = stamp (trial tick) b)
    (ne : x ≠ y) : ¬ Chain thin a b := by
  intro path
  rw [← maxFieldsEq u cold p] at path
  obtain ⟨fwd,agree⟩ := selectedNeeds u cold p chosen wide (basisKept u cold p)
    (inLinks u cold p) (maxWorksF u cold p)
  have need := pathNeeds u cold p (tiedPath u cold p chosen wide fwd agree path tied)
  rw [lx,ly] at need
  exact ne (F.x.inj (onlyX need).symm)

variable (i : Issue v) (x y : XWord)
local notation "landingR" => load p i (F.x x)
local notation "bufferR" => pull p i (F.x y)

noncomputable def gapReverse : Execution (Event p) Nat :=
  recause (execution base) (AM.insert thin bufferR landingR)

local notation "revX" => gapReverse u cold p i x y

structure ReadGap : Prop where
  reads : (base).access landingR = .read ∧ (base).access bufferR = .read
  different : (base).addr landingR ≠ (base).addr bufferR
  original : stamp base landingR = i.start ∧ stamp base bufferR = i.start
  retimed : ∀ tick, stamp (trial tick) landingR = i.start ∧ stamp (trial tick) bufferR = i.start
  first : Consistent (ordered (program base) thin) minX
  second : Consistent (ordered (program base) thin) revX
  missing : ¬ (minX).cause landingR bufferR
  missingBack : ¬ (minX).cause bufferR landingR
  reverse : (revX).cause bufferR landingR
  noForward : ¬ (revX).cause landingR bufferR
  sameRF : (minX).readsFrom = (revX).readsFrom
  sameValue : (minX).readValue = (revX).readValue
  sameCo : (minX).coherence = (revX).coherence
  calendars : ∀ tick, wide tick →
    CalendarAt u cold tick thin minX ∧ CalendarAt u cold tick thin revX
  visible : ∀ live : Event p → Prop, live landingR → live bufferR →
    (maskX revX live).cause bufferR landingR
  cutOld : ∀ k, (maskX revX (byCut base k)).cause bufferR landingR ↔ i.start < k
  cut : ∀ tick k, (maskX revX (byCut (trial tick) k)).cause bufferR landingR ↔ i.start < k

theorem crossRead (ne : x ≠ y) : ReadGap u cold p i x y := by
  have l : label ((base).addr landingR) = .x x := rfl
  have r : label ((base).addr bufferR) = .x y := rfl
  have miss := noMixedX u cold p l r (fun _ _ => rfl) ne
  have other := noMixedX u cold p r l (fun _ _ => rfl) (Ne.symm ne)
  have good := maxWorksF u cold p
  have first := witnessFor u cold p chosen wide (basisKept u cold p) good
  have cov := generatedFor u cold p chosen (basisKept u cold p) good.1
  have diff : (base).addr landingR ≠ (base).addr bufferR := by
    intro eq
    exact ne (F.x.inj (l.symm.trans ((congrArg label eq).trans r)))
  have apart : landingR ≠ bufferR := fun eq => diff (congrArg (base).addr eq)
  obtain ⟨second,back⟩ := invertFree (_root_.W2.Stream.spans u.bytes cold p)
    cov (chain_free first) apart miss
  have rev : (revX).cause bufferR landingR := back
  have rd := _root_.W2.Stream.loadActive u.bytes cold p i (F.x x)
  have left : active base landingR := by
    unfold active
    rw [rd]
    decide
  have right := pullLive u cold p i (F.x y)
  have st : 2*i.start / 2 = i.start := by omega
  refine ⟨⟨rd,rfl⟩,diff,⟨st,st⟩,fun _ => ⟨st,st⟩,first,second,miss,other,rev,?_,
    rfl,rfl,rfl,?_,fun _ a b => ⟨b,a,rev⟩,?_,?_⟩
  · intro edge
    exact second.causeIrrefl _ (second.causeTrans edge rev)
  · exact fun tick h => ⟨good.2.2 _ first tick h,good.2.2 _ second tick h⟩
  · exact tiedCut base (X := revX) rev left right st st
  exact fun tick => tiedCut (trial tick) (X := revX) rev left right st st

theorem cross78 (i : Issue v) : ReadGap u cold p i 7 8 :=
  crossRead u cold p i 7 8 (by decide)

#assert_proof_axioms noMixedX
#assert_proof_axioms crossRead
#assert_proof_axioms cross78
#print axioms cross78
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
