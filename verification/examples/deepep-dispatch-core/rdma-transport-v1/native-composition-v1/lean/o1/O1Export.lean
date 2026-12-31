import O1Inspect

namespace Q1.Progress.Output.All

def encoded (B : Launch) (d : D) (r : R) (e : Item) : List Nat :=
  [e.point.index,e.clock,e.source.val,e.ticket,e.token,(e.key B).2,e.row B d r,
    e.ticket%4,e.ticket/4,e.point.index%4,e.point.index/4]

variable {B : Launch} {v : Pair.Trace B} {d c : D} {r : R} {n : Nat}
  (cold : v.state 0 = Pair.initial B) (seq : UsesTurns v)
include cold seq

theorem exactCount (c d r n) :
    (readout B c d r (evaluate B c n)).entries.length = taken (v.channel c) d r n := by
  have eq := snapshot cold seq c d r n
  rw [observe,sample_eq (congrFun cold c)] at eq
  simp only [readout,eq,List.length_map,List.length_range,taken]

theorem serialized {e} (h : Actual v d r n e) :
    (readout B e.point.channel d r (evaluate B e.point.channel n)).entries[e.point.index]? =
      some (encoded B d r e) := by
  have lt : e.point.index <
      (((evaluate B e.point.channel n).queue d r).state.endp d r).window.done := by
    rw [snapshot cold seq,observe,sample_eq (congrFun cold _)]
    exact h.consumed
  have eq := (read_ok (n := n) cold seq d r e.point e).mpr ⟨h,rfl⟩
  rcases e with ⟨⟨c,j⟩,s,q,x,i⟩
  dsimp only at lt eq
  dsimp only [readout]
  rw [List.getElem?_map,List.getElem?_range lt,Option.map_some,eq]
  rfl

theorem serialized_iff (c d r n j data) :
    (readout B c d r (evaluate B c n)).entries[j]? = some data ↔
      ∃ e, Actual v d r n e ∧ e.point = ⟨c,j⟩ ∧ encoded B d r e = data := by
  constructor
  · intro eq
    have lt := (List.getElem?_eq_some_iff.mp eq).choose
    rw [exactCount cold seq] at lt
    obtain ⟨e,h,idx⟩ := origin cold (show Consumed v d r n ⟨c,j⟩ from lt)
    have same := serialized cold seq h
    rw [idx] at same
    exact ⟨e,h,idx,Option.some.inj (same.symm.trans eq)⟩
  · rintro ⟨e,h,idx,rfl⟩
    have same := serialized cold seq h
    rw [idx] at same
    exact same

#assert_proof_axioms serialized_iff
end Q1.Progress.Output.All
