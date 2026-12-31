import O1Rank

/-! Host row numbering. Sources own adjacent ranges. Within a source the
channel offsets come from B's actual encoded (unrebased) metadata. -/
namespace Q1.Progress.Output
open N9.CoordinatorWindow (hits)
abbrev Key := S × Nat

def before (x y : Key) := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

variable (B : Launch) (d : D) (r : R) (s : S)

def wants (t : Nat) : Prop := t < B.length s ∧ (B.mask s d t).val.testBit r.val = true

def sourceKeys :=
  ((List.range (B.length s)).filter fun t => (B.mask s d t).val.testBit r.val).map fun t => (s,t)

def keys := sourceKeys B d r 0 ++ sourceKeys B d r 1

def segment (c : D) :=
  let a := B.slice c
  (chosenTokens a d r s (a.count s)).map fun t => (s,a.first s+t)

def base (c : D) :=
  (if s = 0 then 0 else (sourceKeys B d r 0).length) +
    (N9.ForwarderBatch.decodePrefix (B.words c d r s).nvlStart).toNat

def row (c : D) (q : Nat) := base B d r s c + hits ((B.slice c).cfg d r) s q

theorem mem (t) : (s,t) ∈ keys B d r ↔ wants B d r s t := by
  rcases two s with eq|eq <;> subst s <;> simp [keys,sourceKeys,wants]

theorem splitSource : sourceKeys B d r s = segment B d r s 0 ++ segment B d r s 1 := by
  have h : List.range (B.length s) = List.range (B.split s) ++
      (List.range (B.length s-B.split s)).map (fun t => B.split s+t) := by
    rw [← List.range_add,Nat.add_sub_of_le (show B.split s ≤ B.length s from Nat.min_le_right _ _)]
  simp [sourceKeys,h,segment,chosenTokens,Launch.slice,Input.flags,List.filter_append,
    List.filter_map,List.map_append,List.map_map,Function.comp_def]

theorem length (c : D) : (segment B d r s c).length = (B.slice c).rowCount d r s := by
  simp [segment,size]

theorem sorted : (keys B d r).Pairwise before := by
  have h (s : S) : (sourceKeys B d r s).Pairwise before := by
    unfold sourceKeys
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range.filter _).imp (fun lt => Or.inr ⟨rfl,lt⟩)
  refine List.pairwise_append.mpr ⟨h 0,h 1,?_⟩
  intro x hx y hy
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨t',_,rfl⟩ := List.mem_map.mp hy
  exact .inl (show (0:S) < 1 by decide)

theorem nodup : (keys B d r).Nodup := by
  apply (sorted B d r).imp
  intro x y lt eq
  subst y
  rcases lt with h|⟨_,h⟩
  · exact (Nat.lt_irrefl _ h).elim
  · exact (Nat.lt_irrefl _ h).elim

theorem sizeEq : (keys B d r).length = (B.slice 0).rows d r + (B.slice 1).rows d r := by
  rw [keys,splitSource,splitSource]
  simp only [List.length_append,length,Input.rows_eq]
  omega

variable {B d r s} {c : D} {t x q j : Nat}

theorem sourceAt {n : Nat} (h : (segment B d r s c)[n]? = some (s,t)) :
    (sourceKeys B d r s)[(N9.ForwarderBatch.decodePrefix (B.words c d r s).nvlStart).toNat+n]? =
      some (s,t) := by
  rw [splitSource]
  rcases two c with eq|eq
  · subst c
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    simp only [Launch.words,ite_true,N9.ForwarderBatch.decodePrefix,Input.encode]
    change (_ ++ _)[0+n]? = _
    rw [Nat.zero_add,List.getElem?_append_left lt]
    exact h
  · subst c
    have off : (N9.ForwarderBatch.decodePrefix (B.words 1 d r s).nvlStart).toNat =
        (segment B d r s 0).length := by
      simp [Launch.words,N9.ForwarderBatch.decodePrefix,Input.encode,length]; omega
    rw [off,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact h

theorem lookup (hit : x ∈ (B.slice c).tokens d s) (eq : (B.slice c).ticket d s x = q)
    (on : ((B.slice c).cfg d r).routed s q = true) :
    (keys B d r)[row B d r s c q]? = some (s,(B.slice c).first s+x) := by
  let a := B.slice c
  have bit : (a.flags s d x).testBit r.val = true := ((a.routed r hit).symm.trans
    (by rw [eq]; exact on))
  have selected : (segment B d r s c)[hits (a.cfg d r) s q]? =
      some (s,a.first s+x) := by
    rw [rank hit eq r,segment,List.getElem?_map,selectAt ((a.mem _ _ _).mp hit).1 bit]
    rfl
  have inSource := sourceAt selected
  rw [keys,row,base,Nat.add_assoc]
  rcases two s with same|same
  · subst s
    rw [ite_eq_left rfl,Nat.zero_add,List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp inSource).choose]
    exact inSource
  · subst s
    rw [ite_eq_right (show (1:S) ≠ 0 by decide),List.getElem?_append_right
      (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact inSource

theorem localize (h : wants B d r s t) :
    ∃ c x, x ∈ (B.slice c).tokens d s ∧ t = (B.slice c).first s+x ∧
      ((B.slice c).cfg d r).routed s ((B.slice c).ticket d s x) = true := by
  have pick : ∃ c x, x < (B.slice c).count s ∧ t = (B.slice c).first s+x := by
    by_cases low : t < B.cut s
    · exact ⟨0,t,(B.partition s t).1.mpr ⟨h.1,low⟩,by simp [Launch.slice]⟩
    · obtain ⟨le,lt⟩ := (B.partition s t).2.mpr ⟨h.1,Nat.le_of_not_gt low⟩
      exact ⟨1,_,lt,(Nat.add_sub_of_le le).symm⟩
  obtain ⟨c,x,lt,eq⟩ := pick
  have bit : ((B.slice c).flags s d x).testBit r.val = true := by
    rw [Input.flags,← eq]; exact h.2
  have yes := ((B.slice c).mem d s x).mpr ⟨lt,fun z => by simp [z] at bit⟩
  exact ⟨c,x,yes,eq,((B.slice c).routed r yes).trans bit⟩

theorem side (h : x ∈ (B.slice c).tokens d s) :
    (B.slice c).first s+x < B.cut s ↔ c = 0 := by
  have lt := (((B.slice c).mem d s x).mp h).1
  rcases two c with e|e
  · subst c
    simpa [Launch.slice] using ((B.partition s x).1.mp lt).2
  · subst c
    have hi := ((B.partition s ((B.slice 1).first s+x)).2.mp
      ⟨Nat.le_add_right _ _,by simpa using lt⟩).2
    exact iff_of_false (Nat.not_lt.mpr hi) (by decide)

#assert_proof_axioms lookup
#assert_proof_axioms localize
#assert_proof_axioms sorted
end Q1.Progress.Output
