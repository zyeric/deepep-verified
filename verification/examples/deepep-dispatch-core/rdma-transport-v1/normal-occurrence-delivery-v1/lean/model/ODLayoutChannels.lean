import ODLayoutFlat
import ProgressLayout

/-! Bind physical input order to the ordinary two-channel Q1 launch.
A split is checked by its actual value, even if the caller provided
a larger cut for a length-zero or length-one input. -/
namespace Q1.OccurrenceDelivery.LayoutSource.Channel
open Q1.Progress (Launch Input)
open Flat

def first (T : Nat) (c : Fin 2) : Nat := min (((T+1)/2)*c.val) T
def stop (T : Nat) (c : Fin 2) : Nat := min (first T c + (T+1)/2) T

def Split (B : Launch) : Prop := ∀ s, B.split s = (B.length s + 1) / 2

def build (b : Batch) (raw : Raw) (total : Nat) (lag : Fin 3) : Launch where
  length := b.length
  cut s := (b.length s + 1) / 2
  mask := word raw total
  nvlLag := lag

structure Consumes (b : Batch) (raw : Raw) (total : Nat) (B : Launch) : Prop where
  sizes : B.length = b.length
  ids : Same b raw
  used : ∀ s t, t < B.length s → ∀ d, B.mask s d t = word raw total s d t

variable {B : Launch} {b : Batch} {raw : Raw} {total : Nat}

theorem built (h : Same b raw) (total : Nat) (lag : Fin 3) :
    Consumes b raw total (build b raw total lag) ∧ Split (build b raw total lag) := by
  refine ⟨⟨rfl,h,fun _ _ _ _ => rfl⟩,?_⟩
  intro s
  simp only [Launch.split,build]
  omega

theorem ranges (split : Split B) (s : Src) (c : Fin 2) :
    (B.slice c).first s = first (B.length s) c ∧
      (B.slice c).count s = stop (B.length s) c - first (B.length s) c := by
  have eq : B.split s = B.source.split s := by
    rw [split s]
    simp only [Launch.split,Launch.source]
    omega
  have a : (B.slice c).first s = (B.source.slice c).first s := by
    simp only [Launch.slice,eq]
  have n : (B.slice c).count s = (B.source.slice c).count s := by
    simp only [Launch.slice,eq,Launch.source]
  rw [a,n]
  exact B.source_range s c

theorem real_split_iff (B : Launch) :
    Split B ↔ ∀ s c, (B.slice c).first s = first (B.length s) c ∧
      (B.slice c).count s = stop (B.length s) c - first (B.length s) c := by
  constructor
  · exact fun h => ranges h
  · intro h s
    have eq := (h s 1).1
    simp only [Launch.slice,first] at eq
    change (if (1 : Fin 2) = 0 then 0 else B.split s) = min (((B.length s+1)/2)*1) _ at eq
    rw [ite_eq_right (by decide),Nat.mul_one] at eq
    omega

theorem slice_live {s : Src} {i : Nat} {c : Fin 2} (hi : i < (B.slice c).count s) :
    (B.slice c).first s + i < B.length s := by
  rcases Q1.Progress.two c with rfl | rfl <;> simp [Launch.slice,Launch.split] at * <;> omega

theorem sender (split : Split B) {s : Src} {i : Nat} {c : Fin 2}
    (hi : i < (B.slice c).count s) :
    let t := (B.slice c).first s + i
    first (B.length s) c ≤ t ∧ t < stop (B.length s) c ∧
      (Input.warp i).val = (t - first (B.length s) c) % 7 ∧
      ∀ w : Fin 7, w.val = (t - first (B.length s) c) % 7 → w = Input.warp i := by
  have rg := ranges split s c
  dsimp only [Input.warp]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro w eq
  exact Fin.ext (show w.val = i % 7 by omega)

theorem Consumes.bound (h : Consumes b raw total B) (s : Src) (t : Nat)
    (live : t < B.length s) (d : Fin 2) :
    B.mask s d t = mask d (total/16) (b.idx (s,t)) :=
  (h.used s t live d).trans (word_eq h.ids total s t (h.sizes ▸ live) d)

theorem selected (h : Consumes b raw total B) (split : Split B)
    (s : Src) (c d : Fin 2) (i : Nat) :
    i ∈ (B.slice c).tokens d s ↔ i < (B.slice c).count s ∧
      (group raw total s d (first (B.length s) c + i)).val ≠ 0 := by
  rw [Input.mem]
  refine and_congr_right fun hi => ?_
  change (B.mask s d ((B.slice c).first s+i)).val ≠ 0 ↔ _
  rw [h.used s _ (slice_live hi) d,(ranges split s c).1,presence]

theorem domains (h : Consumes b raw total B) (s : Src) (d : Fin 2) :
    (B.slice 0).total d s + (B.slice 1).total d s =
      domainReduction (staged b raw) (total/16) d s := by
  rw [B.total,Launch.packets,List.length_map,(counters h.ids total s d 0 0).2.1,
    domainRows,h.sizes]
  apply congrArg List.length
  apply List.filter_congr
  intro t ht
  have live : t < B.length s := by rw [h.sizes]; exact List.mem_range.mp ht
  rw [h.bound s t live d]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,decide_eq_true_eq]
  have check := Table.skip_test d (total/16) (b.idx (s,t))
  exact check.1.symm.trans check.2

theorem readers (h : Consumes b raw total B) (s : Src) (d : Fin 2) (r : Fin 8) :
    (B.slice 0).rowCount d r s + (B.slice 1).rowCount d r s =
      rankReduction (staged b raw) (total/16) d r s := by
  rw [B.readerCount,Launch.packets,List.filter_map,List.length_map,List.filter_filter,
    (counters h.ids total s d r 0).1,rankRows,rankTokens,h.sizes]
  apply congrArg List.length
  apply List.filter_congr
  intro t ht
  have live : t < B.length s := by rw [h.sizes]; exact List.mem_range.mp ht
  have bit : (B.mask s d t).val.testBit r.val = flag d (total/16) (b.idx (s,t)) r := by
    rw [h.bound s t live d,mask,packed_bit]
  simp only [Function.comp_apply,← bit]
  by_cases zero : (B.mask s d t).val = 0 <;> simp [zero]

theorem uneven_cut : min 2 7 ≠ first 7 1 ∧ first 7 1 = 4 := by decide

#assert_proof_axioms built
#assert_proof_axioms ranges
#assert_proof_axioms real_split_iff
#assert_proof_axioms sender
#assert_proof_axioms Consumes.bound
#assert_proof_axioms selected
#assert_proof_axioms domains
#assert_proof_axioms readers
#print axioms ranges
#print axioms sender
#print axioms Consumes.bound
#print axioms selected
#print axioms domains
#print axioms readers
end Q1.OccurrenceDelivery.LayoutSource.Channel
