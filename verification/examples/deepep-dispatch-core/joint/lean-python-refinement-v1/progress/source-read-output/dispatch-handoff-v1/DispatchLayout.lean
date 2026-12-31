import DispatchHandoff

/-! Instantiation of the archived aligned layout. FP inputs are raw
IEEE binary32 words for small positive integers scaled by powers of two. -/
namespace N9.Handoff.Fixed
open JointReceiver

def expertList (s : Fin 2) (t : Nat) :=
  (List.range 16).filter fun rank =>
    (Fixture.tokenMask s (if rank < 8 then 0 else 1) t).testBit (rank%8)

def u32 (v : Nat) : Fin 4294967296 := ⟨v%4294967296,by omega⟩

def scaled (v shift : Nat) : Nat :=
  let e := v.log2
  (127+e-shift)*8388608 + (v-2^e)*2^(23-e)

def source : Source where
  payload s t i :=
    if i < 512 then ⟨1 + (Fixture.sourceRank s * 17 + t*7 + i)%251,by omega⟩
    else ⟨byteAt (scaled (Fixture.sourceRank s * 100 + t*4 + (i-512)/4 + 1) 0)
      ((i-512)%4), by unfold byteAt; omega⟩
  index s t k := u32 ((expertList s t)[k]?.getD 4294967295)
  weight _ _ k := u32 (scaled (k+1) 3)

def fanout (s : Fin 2) (t : Fin 9) (rank : Nat) :=
  (List.range 4).filter fun k => (source.index s t.val k).val == rank

set_option maxHeartbeats 8000000 in
theorem layout (s : Fin 2) (t : Fin 9) (d : Fin 2) (r : Fin 8) :
    (fanout s t (rankOf d r)).length =
      ((Fixture.tokenMask s d t.val).testBit r.val).toNat := by
  decide +revert +kernel

set_option maxHeartbeats 8000000 in
theorem routed (s : Fin 2) (t : Fin 9) (d : Fin 2) (r : Fin 8) :
    (lookup d r s t).isSome = (Fixture.tokenMask s d t.val).testBit r.val := by
  decide +revert +kernel

theorem oneRow (s : Fin 2) (t : Fin 9) (d : Fin 2) (r : Fin 8) :
    (addresses (orderedOutput (wanted d r)) s t).length =
      (fanout s t (rankOf d r)).length := by
  rw [inverse,layout,← routed]
  cases lookup d r s t <;> rfl

theorem count :
    ((List.finRange 2).map fun d =>
      ((List.finRange 8).map fun r => (orderedOutput (wanted d r)).length).sum).sum = 48 := by
  decide

#assert_proof_axioms oneRow
#assert_proof_axioms count
end N9.Handoff.Fixed
