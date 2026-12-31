import DispatchHandoff

namespace N9.Handoff.Cache
open JointReceiver

-- First argument is the channel, second the source domain.
abbrev Split := Fin 2 → Want

def flat (w : Split) := (w 0 0 ++ w 1 0) ++ (w 0 1 ++ w 1 1)

def start (w : Split) (c s : Fin 2) :=
  (if s = 0 then 0 else (w 0 0).length + (w 1 0).length) +
    (if c = 0 then 0 else (w 0 s).length)

-- Lift a rank within the channel-local Book into the rank-major output.
def embed (w : Split) (c : Fin 2) (i : Nat) :=
  if i < (w c 0).length then start w c 0 + i
  else start w c 1 + (i - (w c 0).length)

theorem cudaAddress (w : Split) (c s : Fin 2) (offset : Nat) (ok : offset < (w c s).length) :
    embed w c (rowStart (w c) s + offset) = start w c s + offset := by
  rcases source_cases s with rfl | rfl <;> simp [rowStart,embed,ok] <;> omega

theorem injective (w : Split) (c : Fin 2) {a b : Nat}
    (same : embed w c a = embed w c b) : a = b := by
  rcases source_cases c with rfl | rfl <;>
    simp [embed,start] at same <;> split at same <;> split at same <;> omega

theorem disjoint (w : Split) {a b : Nat}
    (ha : a < (orderedOutput (w 0)).length) :
    embed w 0 a ≠ embed w 1 b := by
  simp [orderedOutput,embed,start] at *
  split <;> split <;> omega

theorem atEmbed (w : Split) (c : Fin 2) {i : Nat}
    (inside : i < (orderedOutput (w c)).length) :
    (flat w)[embed w c i]? = (orderedOutput (w c))[i]? := by
  rcases source_cases c with rfl | rfl <;>
    simp [orderedOutput,flat,embed,start,List.getElem?_append] at * <;>
    split <;> simp_all <;> repeat' first | split | omega | (congr 1; omega)

theorem onto (w : Split) (i : Nat) (hi : i < (flat w).length) :
    ∃ c j, j < (orderedOutput (w c)).length ∧ i = embed w c j := by
  simp [flat] at hi
  by_cases a : i < (w 0 0).length
  · exact ⟨0,i,by simp [orderedOutput]; omega,by simp [embed,start,a]⟩
  by_cases b : i < (w 0 0).length + (w 1 0).length
  · exact ⟨1,i-(w 0 0).length,by simp [orderedOutput]; omega,
      by simp [embed,start]; split <;> omega⟩
  by_cases e : i < (w 0 0).length + (w 1 0).length + (w 0 1).length
  · exact ⟨0,i-(w 1 0).length,by simp [orderedOutput]; omega,
      by simp [embed,start]; split <;> omega⟩
  exact ⟨1,i-(w 0 0).length-(w 0 1).length,by simp [orderedOutput]; omega,
    by simp [embed,start]; split <;> omega⟩

#assert_proof_axioms atEmbed
#assert_proof_axioms onto
end N9.Handoff.Cache
