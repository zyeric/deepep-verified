import ODLayoutChannels
import ODLayoutStride

/-!
Compute both per-channel prefix columns from the flattened input.
Notification reads eight booleans at once and uses a 32-lane reduction.
The producer of the prefix words does not read a Q1 mask, packet or
output key. Theorems below identify the same launch's Q1 metadata.
-/
namespace Q1.OccurrenceDelivery.LayoutSource.Notify
open Q1.Progress (Launch Input)
open N9.ForwarderBatch (PrefixWords decodePrefix)
open Flat Channel

def warp (T : Nat) (c : Fin 2) (marked : Nat → Bool) : Nat :=
  ((List.finRange 32).map fun l =>
    ((Stride.walk (first T c) (stop T c - first T c) l).map fun t =>
      if marked t then 1 else 0).sum).sum

def domain (b : Batch) (raw : Raw) (total : Nat) (s : Src) (c d : Fin 2) : Nat :=
  warp (b.length s) c (fun t => (group raw total s d t).val != 0)

def reader (b : Batch) (raw : Raw) (total : Nat) (s : Src) (c d : Fin 2) (r : Fin 8) : Nat :=
  warp (b.length s) c (fun t => Table.view (group raw total s d t) r)

theorem warp_count (T : Nat) (c : Fin 2) (marked : Nat → Bool) :
    warp T c marked = ((List.range (stop T c - first T c)).filter
      (fun i => marked (first T c + i))).length := by
  rw [warp,Stride.aggregateFlags (stride := 32) (by decide),sumFlags,
    List.range'_eq_map_range,List.filter_map,List.length_map]
  rfl

variable {b : Batch} {raw : Raw} {total : Nat} {B : Launch}

theorem domain_eq (h : Consumes b raw total B) (shape : Split B)
    (s : Src) (c d : Fin 2) :
    domain b raw total s c d = (B.slice c).total d s := by
  rw [domain,warp_count,← h.sizes,← (ranges shape s c).2,← (ranges shape s c).1]
  unfold Input.total Input.tokens
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have live := slice_live (B := B) (s := s) (c := c) (List.mem_range.mp hi)
  change _ = ((B.mask s d ((B.slice c).first s + i)).val != 0)
  rw [h.used s _ live d]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,presence]

theorem reader_eq (h : Consumes b raw total B) (shape : Split B)
    (s : Src) (c d : Fin 2) (r : Fin 8) :
    reader b raw total s c d r = (B.slice c).rowCount d r s := by
  rw [reader,warp_count,← h.sizes,← (ranges shape s c).2,← (ranges shape s c).1]
  unfold Input.rowCount Input.tokens
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  let t := (B.slice c).first s + i
  have live : t < B.length s := slice_live (List.mem_range.mp hi)
  have bit : ((B.slice c).flags s d i).testBit r.val = Table.view (group raw total s d t) r := by
    change (B.mask s d t).val.testBit r.val = _
    rw [h.used s t live d,word,Table.encodeMeta,packed_bit]
  change Table.view (group raw total s d t) r = _
  rw [← bit]
  by_cases zero : (B.slice c).flags s d i = 0 <;> simp [zero]

/-- The two independent reduction traversals agree per input source.
An empty channel contributes zero. -/
theorem agree (h : Consumes b raw total B) (shape : Split B)
    (s : Src) (d : Fin 2) (r : Fin 8) :
    domain b raw total s 0 d + domain b raw total s 1 d =
      domainReduction (staged b raw) (total/16) d s ∧
    reader b raw total s 0 d r + reader b raw total s 1 d r =
      rankReduction (staged b raw) (total/16) d r s := by
  simp only [domain_eq h shape,reader_eq h shape]
  exact ⟨domains h s d,readers h s d r⟩

def preceding (n : Fin 2 → Nat) (c : Fin 2) : Nat := if c = 0 then 0 else n 0
def through (n : Fin 2 → Nat) (c : Fin 2) : Nat := preceding n c + n c

def row (b : Batch) (raw : Raw) (total : Nat) (s : Src) (d : Fin 2) (r : Fin 8) :
    Fin 2 → Nat := fun c => reader b raw total s c d r

def packets (b : Batch) (raw : Raw) (total : Nat) (s : Src) (d : Fin 2) :
    Fin 2 → Nat := fun c => domain b raw total s c d

def written (b : Batch) (raw : Raw) (total : Nat) (s : Src) (c d : Fin 2) (r : Fin 8) :
    PrefixWords :=
  let rows := row b raw total s d r
  let ds := packets b raw total s d
  ⟨-(preceding rows c : Int)-1,-(through rows c : Int)-1,
    -(preceding ds c : Int)-1,-(through ds c : Int)-1⟩

theorem words (h : Consumes b raw total B) (shape : Split B)
    (s : Src) (c d : Fin 2) (r : Fin 8) :
    written b raw total s c d r = B.words c d r s := by
  simp only [written,row,packets,through,preceding,domain_eq h shape,
    reader_eq h shape,Launch.words,Input.encode]

theorem prefix_bounds {f : Fin 2 → Nat} {T : Nat} (totalCount : f 0 + f 1 ≤ T)
    (size : T ≤ 134217728) (c : Fin 2) :
    preceding f c ≤ through f c ∧ through f c ≤ T ∧
    -(2147483648 : Int) < -(through f c : Int) - 1 ∧
    -(through f c : Int) - 1 ≤ -(preceding f c : Int) - 1 ∧
    -(preceding f c : Int) - 1 < 0 := by
  rcases Q1.Progress.two c with rfl | rfl <;> simp [through,preceding] <;> omega

theorem signed (h : Consumes b raw total B) (shape : Split B)
    (s : Src) (size : b.length s ≤ 134217728) (c d : Fin 2) (r : Fin 8) :
    let x := written b raw total s c d r;
    -(2147483648 : Int) < x.rdmaEnd ∧ x.rdmaEnd ≤ x.rdmaStart ∧ x.rdmaStart < 0 ∧
    -(2147483648 : Int) < x.nvlEnd ∧ x.nvlEnd ≤ x.nvlStart ∧ x.nvlStart < 0 := by
  obtain ⟨ds,rs⟩ := agree h shape s d r
  have bounds := reduced_bounds (staged b raw) total d r 0 s
  have nd := prefix_bounds (f := packets b raw total s d)
    (Nat.le_trans (Nat.le_of_eq ds) bounds.2.1) size c
  have nr := prefix_bounds (f := row b raw total s d r)
    (Nat.le_trans (Nat.le_of_eq rs) bounds.1) size c
  exact ⟨nd.2.2.1,nd.2.2.2.1,nd.2.2.2.2,nr.2.2⟩

theorem remaining (h : Consumes b raw total B) (shape : Split B)
    (s : Src) (c d : Fin 2) (r : Fin 8) :
    let x := written b raw total s c d r
    x.ready ∧ x.remaining = (B.slice c).total d s ∧
    decodePrefix x.nvlEnd - decodePrefix x.nvlStart = (B.slice c).rowCount d r s := by
  rw [words h shape]
  have rebased := B.rebase c d r s
  exact ⟨rebased.1,rebased.2.2.1,rebased.2.2.2.2⟩

/-- Which of the 18 prefix fields is written by each of the 32 lanes. -/
def laneValue (b : Batch) (raw : Raw) (total : Nat) (s : Src) (c d : Fin 2) (l : Nat) :
    Option Int :=
  let rows := row b raw total s d (Fin.ofNat 8 (l%8))
  let ds := packets b raw total s d
  if l < 8 then some (-(preceding rows c : Int)-1)
  else if l < 16 then some (-(through rows c : Int)-1)
  else if l = 16 then some (-(preceding ds c : Int)-1)
  else if l = 17 then some (-(through ds c : Int)-1)
  else none

theorem lanes (h : Consumes b raw total B) (shape : Split B) (s : Src)
    (c d : Fin 2) (r : Fin 8) :
    let get := laneValue b raw total s c d
    let x := B.words c d r s
    get r.val = some x.nvlStart ∧ get (8+r.val) = some x.nvlEnd ∧
    get 16 = some x.rdmaStart ∧ get 17 = some x.rdmaEnd ∧
    ∀ l, 18 ≤ l → get l = none := by
  have low : Fin.ofNat 8 (r.val % 8) = r := by
    apply Fin.ext
    change r.val % 8 % 8 = r.val
    omega
  have high : Fin.ofNat 8 ((8+r.val) % 8) = r := by
    rw [show (8+r.val) % 8 = r.val % 8 by omega]
    exact low
  rw [← words h shape]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [laneValue,ite_eq_left r.isLt,low]
    rfl
  · rw [laneValue,ite_eq_right (by omega),ite_eq_left (by omega),high]
    rfl
  · rfl
  · rfl
  · intro l late
    simp [laneValue,show ¬ l < 8 by omega,show ¬ l < 16 by omega,
      show l ≠ 16 by omega,show l ≠ 17 by omega]

#assert_proof_axioms lanes
#print axioms lanes
#assert_proof_axioms warp_count
#assert_proof_axioms reader_eq
#assert_proof_axioms domain_eq
#assert_proof_axioms agree
#assert_proof_axioms words
#assert_proof_axioms signed
#assert_proof_axioms remaining
#print axioms reader_eq
#print axioms domain_eq
#print axioms agree
#print axioms words
#print axioms signed
#print axioms remaining
end Q1.OccurrenceDelivery.LayoutSource.Notify
