import O1Core

/-! A Combine-side consumer. A query enters with a source and an
absolute token. Both ordinal tables reset at the channel boundary.
This layer reads the input masks and metadata, including for a miss. -/
namespace Q1.Progress.Output.Inverse
open N9.CoordinatorWindow (hits)

variable (B : Launch) (d : D) (r : R) (s : S) (t : Nat)

def channel : D := if t < B.cut s then 0 else 1

def offset := t - (B.slice (channel B s t)).first s

def query :=
  let c := channel B s t
  NormalCombine.reverseRow (masks (B.slice c) d s) r.val (base B d r s c) (offset B s t)

theorem absolute : (B.slice (channel B s t)).first s + offset B s t = t := by
  by_cases lt : t < B.cut s <;> simp [offset,channel,lt,Launch.slice,Launch.split] <;> omega

theorem inRange : offset B s t < (B.slice (channel B s t)).count s ↔ t < B.length s := by
  by_cases lt : t < B.cut s <;> simp [offset,channel,lt,Launch.slice,Launch.split] <;> omega

theorem maskAt :
    (B.slice (channel B s t)).flags s d (offset B s t) = (B.mask s d t).val := by
  rw [Input.flags,absolute]
  rfl

variable {B d r s t} {k : Nat} {a : Input}

theorem outside (large : a.count s ≤ t) (d : D) (r : R) (base : Nat) :
    NormalCombine.reverseRow (masks a d s) r.val base t = none := by
  have le : (NormalCombine.notify (NormalCombine.rdma (masks a d s))).length ≤ t := by
    simpa [NormalCombine.notify,NormalCombine.scan_length,NormalCombine.rdma,masks] using large
  unfold NormalCombine.reverseRow NormalCombine.select
  rw [List.getElem?_eq_none le]
  rfl

theorem miss (off : ¬ wants B d r s t) : query B d r s t = none := by
  by_cases lt : t < B.length s
  · have no : (B.mask s d t).val.testBit r.val ≠ true := fun yes => off ⟨lt,yes⟩
    rw [query,reverse ((inRange B s t).mpr lt),maskAt,ite_eq_right no]
  · exact outside (Nat.le_of_not_gt (fun h => lt ((inRange B s t).mp h))) d r _

theorem hit (yes : wants B d r s t) :
    ∃ j, query B d r s t = some j ∧ (keys B d r)[j]? = some (s,t) := by
  let c := channel B s t
  let x := offset B s t
  let a := B.slice c
  have bit : (a.flags s d x).testBit r.val = true :=
    (congrArg (fun m : Nat => m.testBit r.val) (maskAt B d s t)).trans yes.2
  have lt : x < a.count s := (inRange B s t).mpr yes.1
  have m := (a.mem d s x).mpr ⟨lt,fun z => by simp [z] at bit⟩
  have on := (a.routed r m).trans bit
  refine ⟨row B d r s c (a.ticket d s x),?_,?_⟩
  · change NormalCombine.reverseRow (masks a d s) r.val (base B d r s c) x = _
    rw [reverse lt,ite_eq_left bit,row,rank m rfl r]
  · have found := Output.lookup (B := B) (c := c) m rfl on
    exact found.trans (congrArg (fun z => some (s,z)) (absolute B s t))

theorem query_iff :
    query B d r s t = some k ↔ (keys B d r)[k]? = some (s,t) := by
  by_cases on : wants B d r s t
  · obtain ⟨j,got,entry⟩ := hit on
    constructor
    · intro eq
      have jk := Option.some.inj (got.symm.trans eq)
      exact jk ▸ entry
    · intro eq
      have bound := (List.getElem?_eq_some_iff.mp entry).choose
      have jk := ((nodup B d r).getElem?_inj bound).mp (entry.trans eq.symm)
      exact jk ▸ got
  · constructor
    · intro eq; rw [miss on] at eq; contradiction
    · intro eq
      exact (on ((mem B d r s t).mp (List.mem_of_getElem? eq))).elim

theorem query_none :
    query B d r s t = none ↔ ¬ wants B d r s t := by
  constructor
  · intro no yes
    obtain ⟨_,eq,_⟩ := hit yes
    rw [no] at eq
    contradiction
  · exact miss

theorem recut {C : Launch} (same : Routes B C d r) (s : S) (t : Nat) :
    query B d r s t = query C d r s t := by
  by_cases on : wants B d r s t
  · obtain ⟨j,got,entry⟩ := hit on
    rw [same.same] at entry
    exact got.trans (query_iff.mpr entry).symm
  · exact (miss on).trans (miss (fun h => on ((same s t).mpr h))).symm

#assert_proof_axioms query_iff
#assert_proof_axioms query_none
#assert_proof_axioms recut
end Q1.Progress.Output.Inverse
