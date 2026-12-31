import CommVerify.EventGraph

namespace CommVerify.CellReadback
open EventGraph

variable {E : Type u} {A : Type v} {V : Type w} {I : Type x}
  {p : Program E A V} {e : Execution E V} {put : I → E} {j : I} {u : E}

/-- Project a single actual read, not a total read function on tickets.
The index relation may include bounds and the physical byte or lane.
Only aliased writes have to be comparable with this ticket. -/
structure Window (p : Program E A V) (e : Execution E V) (put : I → E)
    (j : I) (u : E) (aliasAt prior : I → I → Prop) : Prop where
  read : p.access u = .read
  write : p.access (put j) = .write
  live : ¬ p.initializes (put j)
  address : p.address u = p.address (put j)
  cover : ∀ z, p.access z = .write → p.address z = p.address (put j) →
    p.initializes z ∨ ∃ i, aliasAt i j ∧ z = put i
  order : ∀ i, aliasAt i j → i = j ∨ prior i j ∨ prior j i
  older : ∀ i, aliasAt i j → prior i j → e.cause (put i) (put j)
  reuse : ∀ i, aliasAt i j → prior j i → e.cause u (put i)

variable {aliasAt prior : I → I → Prop}

/-- Shared classification also works for reads imported through a proxy. -/
theorem Window.candidates (w : Window p e put j u aliasAt prior) (ok : Consistent p e)
    (z : E) (wr : p.access z = .write) (addr : p.address z = p.address u) :
    z = put j ∨ e.coherence z (put j) ∨ e.cause u z := by
  have same := addr.trans w.address
  rcases w.cover z wr same with init | ⟨i, alias, rfl⟩
  · exact .inr (.inl (ok.initializationCoherent wr w.write same init w.live))
  rcases w.order i alias with eq | lt | gt
  · exact .inl (congrArg put eq)
  · exact .inr (.inl (ok.causalWritesCoherent wr w.write same (w.older i alias lt)))
  exact .inr (.inr (w.reuse i alias gt))

/-- Only direct visibility discharges readiness with a cause edge. -/
theorem currentAt (ok : Consistent p e) (w : Window p e put j u aliasAt prior)
    (ready : e.cause (put j) u) :
    e.readsFrom u = put j ∧ e.readValue u = p.writeValue (put j) := by
  have rf := ok.readsFromUnique w.read ready (w.candidates ok)
  exact ⟨rf, (ok.valueAgreement w.read).trans (congrArg p.writeValue rf)⟩

/-- The stronger single-reader interface is optional. It derives write order
by chaining publication and reuse rather than assuming a single producer. -/
theorem current (ok : Consistent p e) (get : I → E)
    (rd : p.access (get j) = .read) (wr : p.access (put j) = .write)
    (live : ¬ p.initializes (put j)) (addr : p.address (get j) = p.address (put j))
    (cover : ∀ z, p.access z = .write → p.address z = p.address (put j) →
      p.initializes z ∨ ∃ i, aliasAt i j ∧ z = put i)
    (order : ∀ i, aliasAt i j → i = j ∨ prior i j ∨ prior j i)
    (ready : ∀ i, e.cause (put i) (get i))
    (reuse : ∀ i, aliasAt i j →
      (prior i j → e.cause (get i) (put j)) ∧ (prior j i → e.cause (get j) (put i))) :
    e.readsFrom (get j) = put j ∧ e.readValue (get j) = p.writeValue (put j) :=
  currentAt ok (aliasAt := aliasAt) (prior := prior)
    ⟨rd, wr, live, addr, cover, order,
      fun i a h => ok.causeTrans (ready i) ((reuse i a).1 h), fun i a => (reuse i a).2⟩
    (ready j)

end CommVerify.CellReadback
