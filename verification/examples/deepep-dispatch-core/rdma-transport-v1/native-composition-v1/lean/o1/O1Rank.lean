import O1Cursor
import CombineIndex

/-! Compress twice, first dropping zero masks for a destination, then
taking the reader bit. The first rank is the RDMA ticket. The second
is independent of both sources' merge order. -/
namespace Q1.Progress.Output
open N9.CoordinatorWindow (hits)
variable (a : Input) (d : D) (r : R) (s : S)

def chosenTokens (n : Nat) :=
  (List.range n).filter fun t => (a.flags s d t).testBit r.val

def masks := (List.range (a.count s)).map (a.flags s d)

theorem splitAtToken {n t : Nat} (h : t < n) :
    List.range n = List.range t ++ t :: (List.range n).drop (t+1) := by
  have p := List.take_append_drop (t+1) (List.range n)
  rw [List.take_range,Nat.min_eq_left h,List.range_succ,List.append_assoc] at p
  exact p.symm

theorem compact (n : Nat) :
    (((List.range n).filter (fun i => a.flags s d i != 0)).filter
      (fun t => (a.flags s d t).testBit r.val)) = chosenTokens a d r s n := by
  unfold chosenTokens
  rw [List.filter_filter]
  congr 1
  funext t
  by_cases z : a.flags s d t = 0 <;> simp [z]

theorem size : a.rowCount d r s = (chosenTokens a d r s (a.count s)).length := by
  rw [Input.rowCount,Input.tokens,compact]

variable {a d s r} {t q : Nat}

theorem takeTicket (mem : t ∈ a.tokens d s) :
    (a.tokens d s).take (a.ticket d s t) =
      (List.range t).filter (fun i => a.flags s d i != 0) := by
  obtain ⟨lt,ne⟩ := (a.mem d s t).mp mem
  have pre : t ∉ (List.range t).filter (fun i => a.flags s d i != 0) := by simp
  have cut := splitAtToken lt
  unfold Input.ticket Input.tokens
  rw [cut,List.filter_append,List.filter_cons,ite_eq_left (bne_iff_ne.mpr ne),
    List.idxOf_append,ite_eq_right pre,List.idxOf_cons_self,Nat.zero_add,List.take_left]

theorem rank (mem : t ∈ a.tokens d s) (eq : a.ticket d s t = q) (r : R) :
    hits (a.cfg d r) s q = (chosenTokens a d r s t).length := by
  subst q
  rw [a.countHits d r s _ (Nat.le_of_lt (a.ticket_lt mem)),takeTicket mem,compact]

theorem selectAt (lt : t < a.count s) (hit : (a.flags s d t).testBit r.val = true) :
    (chosenTokens a d r s (a.count s))[(chosenTokens a d r s t).length]? = some t := by
  unfold chosenTokens
  rw [splitAtToken lt,List.filter_append,List.filter_cons,ite_eq_left hit,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem reverse (lt : t < a.count s) (base : Nat) (d : D) (r : R) :
    NormalCombine.reverseRow (masks a d s) r.val base t =
    if (a.flags s d t).testBit r.val then
      some (base + (chosenTokens a d r s t).length) else none := by
  let pre := (List.range t).map (a.flags s d)
  let post := ((List.range (a.count s)).drop (t+1)).map (a.flags s d)
  have len : pre.length = t := by simp [pre]
  have eq : masks a d s = pre ++ a.flags s d t :: post := by
    rw [masks,splitAtToken lt,List.map_append,List.map_cons]
  have val := NormalCombine.reverseRow_eq pre post (a.flags s d t) r.val base
  rw [len,← eq] at val
  simpa [pre,chosenTokens,List.filter_map,Function.comp_def] using val

#assert_proof_axioms rank
#assert_proof_axioms reverse
end Q1.Progress.Output
