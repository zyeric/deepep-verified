import O1Generation

/-! A second generation cannot overwrite the logical NVL slot until
the earlier request has actually finished. The statement refers to
the consumer counter, not merely a matching modular address. -/
namespace Q1.Progress.Output
open N9.ForwarderBatch (State Step reached_nvl_bounds)
variable {a : Input} {u : Run a} {d : D} {r : R} {s t : S}
  {q i j q' i' j' b k p l f : Nat}

theorem Copy.space (x : Copy u d r s q j i) :
    j < 4 + (u.owner d r i).nvlHead ∧
    (u.owner d r i).nvlHead ≤ taken u d r i := by
  have room {v w : State} {slot : Nat} (ok : N9.ForwarderBatch.Reached (a.cfg d r) v)
      (step : Step (a.cfg d r) v (.copyToNvl s q slot) w) :
      v.nvlTail < 4 + v.nvlHead := by
    cases step with
    | @copy batch phase _ =>
      have res := (reached_nvl_bounds ok (a.formed d r).2.1).2
      simp only [phase] at res
      obtain ⟨⟨tail,space⟩,lt⟩ := res
      change v.nvlPublished + 2 ≤ 4 + v.nvlHead at space
      change batch.sent < 2 at lt
      omega
  have port := (u.sound i).endp d r
  have z := N9.Batching.reachable (a.policy_valid d r) port.ring
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq x.index.symm) (room port.reached (u.emitted x.event)),
    Nat.le_trans port.cached z.returned⟩

theorem Path.reuse (first : Path u d r s q j b i k p l f)
    (next : Copy u d r t q' j' i') (earlier : j < j') (slot : j%4 = j'%4) :
    f < i' ∧ j < (u.owner d r i').nvlHead ∧ j/4 < j'/4 := by
  have prev : j < (u.owner d r i').nvlHead := by have := next.space.1; omega
  exact ⟨crosses (takenMono u d r) first.finish (Nat.lt_of_lt_of_le prev next.space.2),
    prev,by omega⟩

theorem Copy.previous (cold : u.state 0 = World.initial a)
    (now : Copy u d r s q j i) (wrap : 4 ≤ j) :
    ∃ s' q' b' i' k' p' l' f', f' < i ∧
      Path u d r s' q' (j-4) b' i' k' p' l' f' ∧
      (j-4)%4 = j%4 ∧ (j-4)/4+1 = j/4 := by
  have hi := now.space
  have prior : j-4 < taken u d r i := by omega
  obtain ⟨s',q',b',i',k',p',l',f',lt,h⟩ := path cold prior
  exact ⟨s',q',b',i',k',p',l',f',lt,h,by omega,by omega⟩

#assert_proof_axioms Copy.space
#assert_proof_axioms Path.reuse
#assert_proof_axioms Copy.previous
end Q1.Progress.Output
