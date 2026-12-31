import EVByteTighten

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {E A V : Type} {P : Program E A V} {X : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {a b c : E}

/-- Strictly increasing on the added comparisons even when the
    carrier contains an unbounded initial memory. -/
def height (P : Program E A V) (N : E → Nat) (a : E) : Nat :=
  2*N a + if P.access a = .read then 1 else 0

theorem ascend (hit : Local P quiet N a b) : height P N a < height P N b := by
  unfold height
  rcases hit.order with lt|⟨eq,wr,rd⟩
  · split <;> split <;> omega
  rw [eq,wr,rd]
  exact Nat.lt_succ_self _

def NextWrite (P : Program E A V) (N : E → Nat) (a b : E) : Prop :=
  P.access b = .write ∧ N a < N b ∧
  (¬ ∃ c, P.address a = P.address c ∧ P.access c = .write ∧ N a < N c ∧ N c < N b) ∧
  (P.access a = .write →
    ¬ ∃ c, P.address a = P.address c ∧ P.access c = .read ∧ N c = N a)

/-- An operational test requiring no input RF. Either match a writer
    to its readers at this ticket, or finish all readers (if no reader
    exists, the writer) before the next live writer of this byte. -/
def Adjacent (P : Program E A V) (quiet : E → Prop) (N : E → Nat) (a b : E) : Prop :=
  quiet b ∧ P.address a = P.address b ∧ P.access a ≠ .other ∧
    ((P.access a = .write ∧ P.access b = .read ∧ N a = N b) ∨ NextWrite P N a b)

theorem Adjacent.localEdge (h : Adjacent P quiet N a b) (d : Data P X quiet N) :
    Local P quiet N a b := by
  obtain ⟨qb,same,fa,kind⟩ := h
  refine ⟨(d.closed _ _ same).mpr qb,qb,same,fa,?_,?_⟩
  · rcases kind with ⟨_,rd,_⟩|⟨wr,_⟩
    · simp [rd]
    simp [wr]
  rcases kind with ⟨wr,rd,eq⟩|⟨_,lt,_⟩
  · exact .inr ⟨eq,wr,rd⟩
  exact .inl lt

theorem Adjacent.direct (h : Adjacent P quiet N a b) (d : Data P X quiet N) :
    ¬ ∃ c, Local P quiet N a c ∧ Local P quiet N c b := by
  rintro ⟨i,ai,ib⟩
  rcases h.2.2.2 with ⟨wa,rb,eq⟩|⟨wb,lt,noWrite,noRead⟩
  · have a0 := ascend ai
    have b0 := ascend ib
    have near : height P N b = height P N a + 1 := by simp [height,eq,wa,rb]
    omega
  have prior : N i < N b := by
    rcases ib.order with less|⟨_,_,readB⟩
    · exact less
    cases wb.symm.trans readB
  rcases ai.order with after|⟨atA,writeA,readI⟩
  · have activeI := ai.last
    cases kind : P.access i with
    | other => exact activeI kind
    | write => exact noWrite ⟨i,ai.addr,kind,after,prior⟩
    | read =>
      have eq := d.rf i ai.right kind
      exact noWrite ⟨X.readsFrom i,ai.addr.trans (d.ok.rfSameAddress kind).symm,
        d.ok.rfIsWrite kind,by rw [eq];exact after,by rw [eq];exact prior⟩
  exact noRead writeA ⟨i,ai.addr,readI,atA.symm⟩

#assert_proof_axioms ascend
#assert_proof_axioms Adjacent.localEdge
#assert_proof_axioms Adjacent.direct
#print axioms Adjacent.direct
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
