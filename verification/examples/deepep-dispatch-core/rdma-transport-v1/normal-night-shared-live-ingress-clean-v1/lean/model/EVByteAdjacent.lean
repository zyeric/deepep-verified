import EVByteHeight

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {E A V : Type} {P : Program E A V} {X : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {a b c : E}

theorem adjacentOfDirect (d : Data P X quiet N) (hit : Local P quiet N a b)
    (direct : ¬ ∃ m, Local P quiet N a m ∧ Local P quiet N m b) :
    Adjacent P quiet N a b := by
  refine ⟨hit.right,hit.addr,hit.first,?_⟩
  rcases hit.order with lt|⟨eq,wr,rd⟩
  · have wb : P.access b = .write := by
      cases what : P.access b with
      | write => rfl
      | other => exact False.elim (hit.last what)
      | read =>
        have rb := d.ok.rfSameAddress what
        have nb := d.rf b hit.right what
        have last : Local P quiet N (X.readsFrom b) b :=
          commLocal d hit.right (.readsFrom what)
        exact False.elim (direct ⟨X.readsFrom b,⟨hit.left,last.left,hit.addr.trans rb.symm,
          hit.first,last.first,.inl (by rw [nb];exact lt)⟩,last⟩)
    refine .inr ⟨wb,lt,?_,?_⟩
    · rintro ⟨i,eq,wi,early,late⟩
      have qi := (d.closed _ _ eq).mp hit.left
      have ai : P.access i ≠ .other := by simp [wi]
      exact direct ⟨i,⟨hit.left,qi,eq,hit.first,ai,.inl early⟩,
        ⟨qi,hit.right,eq.symm.trans hit.addr,ai,hit.last,.inl late⟩⟩
    rintro wa ⟨i,eq,ri,same⟩
    have qi := (d.closed _ _ eq).mp hit.left
    have ai : P.access i ≠ .other := by simp [ri]
    exact direct ⟨i,⟨hit.left,qi,eq,hit.first,ai,.inr ⟨same.symm,wa,ri⟩⟩,
      ⟨qi,hit.right,eq.symm.trans hit.addr,ai,hit.last,.inl (by rw [same];exact lt)⟩⟩
  exact .inl ⟨wr,rd,eq⟩

theorem generate (d : Data P X quiet N) {R : E → E → Prop}
    (tr : ∀ i j k, R i j → R j k → R i k)
    (near : ∀ i j, Adjacent P quiet N i j → R i j) :
    ∀ i j, Local P quiet N i j → R i j := by
  have go (k : Nat) : ∀ i j, height P N j - height P N i ≤ k → Local P quiet N i j → R i j := by
    induction k with
    | zero =>
      intro i j le edge
      have lt := ascend edge
      omega
    | succ k earlier =>
      intro i j le edge
      by_cases mid : ∃ m, Local P quiet N i m ∧ Local P quiet N m j
      · obtain ⟨m,left,right⟩ := mid
        have a0 := ascend left
        have b0 := ascend right
        exact tr i m j (earlier i m (by omega) left) (earlier m j (by omega) right)
      exact near i j (adjacentOfDirect d edge mid)
  exact fun i j => go _ i j (Nat.le_refl _)

theorem onlyAdjacent (d : Data P X quiet N) {R : E → E → Prop}
    (tr : ∀ i j k, R i j → R j k → R i k) :
    (∀ i j, Local P quiet N i j → R i j) ↔
    (∀ i j, Adjacent P quiet N i j → R i j) :=
  ⟨fun all i j hit => all i j (hit.localEdge d),generate d tr⟩

#assert_proof_axioms adjacentOfDirect
#assert_proof_axioms generate
#assert_proof_axioms onlyAdjacent
#print axioms onlyAdjacent
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
