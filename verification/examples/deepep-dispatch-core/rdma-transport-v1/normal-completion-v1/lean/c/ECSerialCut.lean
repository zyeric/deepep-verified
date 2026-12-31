import CommVerify.EventGraph

/-! A stronger, clocked whole-cell program. Each active write has a
reader and a strict interval separating the reader from other generations.
Only used to prove non-vacuity, never to replace an external execution. -/
namespace EveningC.SerialCut
open CommVerify.EventGraph

abbrev Time := Nat × Nat

def lt (i j : Time) := i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2

theorem trans {i j k : Time} (a : lt i j) (b : lt j k) : lt i k := by
  unfold lt at *
  omega

theorem irrefl (i : Time) : ¬ lt i i := by simp [lt]

structure Schedule (E A : Type) where
  access : E → Access
  addr : E → A
  value : E → Nat
  time : E → Time
  fromWrite : E → E

variable {E A : Type} (s : Schedule E A)

def prior (x y : E) := lt (s.time x) (s.time y)

def program : Program E A Nat where
  access := s.access
  address := s.addr
  writeValue := s.value
  programOrder := prior s
  release _ := False
  acquire _ := False
  scopeCompatible _ _ := False
  initializes _ := False

def execution : Execution E Nat where
  readsFrom := s.fromWrite
  readValue i := s.value (s.fromWrite i)
  coherence i j := s.access i = .write ∧ s.access j = .write ∧
    s.addr i = s.addr j ∧ prior s i j
  cause := prior s

structure Span (r : E) : Prop where
  writer : s.access (s.fromWrite r) = .write
  alias : s.addr (s.fromWrite r) = s.addr r
  supply : prior s (s.fromWrite r) r
  separated : ∀ z, s.access z = .write → s.addr z = s.addr r →
    z = s.fromWrite r ∨ prior s z (s.fromWrite r) ∨ prior s r z

structure Valid : Prop where
  reads : ∀ r, s.access r = .read → Span s r
  used : ∀ z, s.access z = .write → ∃ r, s.access r = .read ∧ s.fromWrite r = z

variable {s}

theorem consistent (h : Valid s) : Consistent (program s) (execution s) where
  rfIsWrite rd := (h.reads _ rd).writer
  rfSameAddress rd := (h.reads _ rd).alias
  valueAgreement _ := rfl
  programOrderCausal p := p
  directSyncCausal _ h := False.elim h
  causeTrans a b := trans a b
  causeIrrefl i := irrefl (s.time i)
  coherenceTyped co := ⟨co.1,co.2.1,co.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl i co := irrefl _ co.2.2.2
  coherenceTotal := by
    intro i j wi wj eq ne
    obtain ⟨r,rd,rfl⟩ := h.used i wi
    have y := h.reads r rd
    rcases y.separated j wj (Eq.trans (Eq.symm eq) y.alias) with same | before | after
    · exact (ne same.symm).elim
    · exact .inr ⟨wj,wi,Eq.symm eq,before⟩
    · exact .inl ⟨wi,wj,eq,trans y.supply after⟩
  causalWritesCoherent wi wj eq p := ⟨wi,wj,eq,p⟩
  initializationCoherent _ _ _ h := False.elim h
  noCommunicationCycle := by
    intro i j edge comm
    cases comm with
    | readsFrom read => exact irrefl _ (trans edge (h.reads _ read).supply)
    | fromRead read co =>
      have y := h.reads _ read
      rcases y.separated i co.2.1 (co.2.2.1.symm.trans y.alias) with same | before | after
      · subst i
        exact irrefl _ co.2.2.2
      · exact irrefl _ (trans before co.2.2.2)
      · exact irrefl _ (trans edge after)

/-- Selection is forced in *every* consistent execution of this program. -/
theorem forced {X : Execution E Nat} (h : Valid s) (ok : Consistent (program s) X)
    {r : E} (rd : s.access r = .read) : X.readsFrom r = s.fromWrite r := by
  have y := h.reads r rd
  apply ok.readsFromUnique rd (ok.programOrderCausal y.supply)
  intro z wr addr
  rcases y.separated z wr addr with same | before | after
  · exact .inl same
  · exact .inr (.inl (ok.causalWritesCoherent wr y.writer (Eq.trans addr y.alias.symm)
      (ok.programOrderCausal before)))
  · exact .inr (.inr (ok.programOrderCausal after))

#print axioms consistent
#print axioms forced
end EveningC.SerialCut
