import ECSerialCut
import CommVerify.ProofAudit

/-! A last write may have no reader. Preserve all existing reads, allow
one such future write at each address and require it to be later than
every read at that address. No value comparison can justify this step. -/
namespace EveningC.SerialCut
open CommVerify.EventGraph
variable {E A : Type} {s : Schedule E A} {mode : E → Access}

def replace (s : Schedule E A) (mode : E → Access) := {s with access := mode}

def Extra (s : Schedule E A) (mode : E → Access) (z : E) :=
  mode z = .write ∧ s.access z ≠ .write

structure Tail (s : Schedule E A) (mode : E → Access) : Prop where
  old : Valid s
  reads : ∀ i, mode i = .read ↔ s.access i = .read
  writes : ∀ i, s.access i = .write → mode i = .write
  same : ∀ i j, Extra s mode i → Extra s mode j → s.addr i = s.addr j → i = j
  last : ∀ r j, s.access r = .read → Extra s mode j → s.addr j = s.addr r → prior s r j

namespace Tail
variable (h : Tail s mode)
include h

theorem span {r : E} (rd : mode r = .read) : Span (replace s mode) r := by
  have orig := (h.reads _).mp rd
  have y := h.old.reads r orig
  refine ⟨h.writes _ y.writer,y.alias,y.supply,?_⟩
  intro j wr eq
  by_cases there : s.access j = .write
  · exact y.separated j there eq
  · exact .inr (.inr (h.last r j orig ⟨wr,there⟩ eq))

theorem writer {i j : E} (w : s.access i = .write) (x : Extra s mode j)
    (same : s.addr i = s.addr j) : prior s i j := by
  obtain ⟨r,rd,rfl⟩ := h.old.used i w
  have y := h.old.reads r rd
  exact trans y.supply (h.last r j rd x (same.symm.trans y.alias))

theorem comparable {i j : E} (wi : mode i = .write) (wj : mode j = .write)
    (eq : s.addr i = s.addr j) (ne : i ≠ j) : prior s i j ∨ prior s j i := by
  by_cases a : s.access i = .write
  · by_cases b : s.access j = .write
    · rcases (consistent h.old).coherenceTotal a b eq ne with l | r
      · exact .inl l.2.2.2
      · exact .inr r.2.2.2
    · exact .inl (h.writer a ⟨wj,b⟩ eq)
  by_cases b : s.access j = .write
  · exact .inr (h.writer b ⟨wi,a⟩ eq.symm)
  exact False.elim (ne (h.same i j ⟨wi,a⟩ ⟨wj,b⟩ eq))

theorem consistentAt : Consistent (program (replace s mode)) (execution (replace s mode)) where
  rfIsWrite rd := (h.span rd).writer
  rfSameAddress rd := (h.span rd).alias
  valueAgreement _ := rfl
  programOrderCausal p := p
  directSyncCausal _ r := False.elim r
  causeTrans a b := trans a b
  causeIrrefl i := irrefl (s.time i)
  coherenceTyped co := ⟨co.1,co.2.1,co.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl i co := irrefl _ co.2.2.2
  coherenceTotal := by
    intro i j wi wj eq ne
    rcases h.comparable wi wj eq ne with l | r
    · exact .inl ⟨wi,wj,eq,l⟩
    · exact .inr ⟨wj,wi,Eq.symm eq,r⟩
  causalWritesCoherent wi wj eq p := ⟨wi,wj,eq,p⟩
  initializationCoherent _ _ _ z := False.elim z
  noCommunicationCycle := by
    intro i j edge comm
    cases comm with
    | readsFrom rd => exact irrefl _ (trans edge (h.span rd).supply)
    | fromRead rd co =>
      have y := h.span rd
      rcases y.separated i co.2.1 (co.2.2.1.symm.trans y.alias) with same | before | after
      · subst i
        exact irrefl _ co.2.2.2
      · exact irrefl _ (trans before co.2.2.2)
      · exact irrefl _ (trans edge after)

/-- The schedule is only a nonvacuity witness. The program fixes the
reader's source even when the rest of the execution is not specified. -/
theorem all {X : Execution E Nat} (ok : Consistent (program (replace s mode)) X)
    {r : E} (rd : mode r = .read) :
    X.readsFrom r = s.fromWrite r ∧ X.readValue r = s.value (s.fromWrite r) := by
  have y := h.span rd
  have src : X.readsFrom r = s.fromWrite r := by
    apply ok.readsFromUnique rd (ok.programOrderCausal y.supply)
    intro z wr addr
    rcases y.separated z wr addr with same | before | after
    · exact .inl same
    · exact .inr (.inl (ok.causalWritesCoherent wr y.writer (Eq.trans addr y.alias.symm)
        (ok.programOrderCausal before)))
    · exact .inr (.inr (ok.programOrderCausal after))
  exact ⟨src,(ok.valueAgreement rd).trans (congrArg s.value src)⟩

end Tail

#assert_proof_axioms Tail.span
#assert_proof_axioms Tail.comparable
#assert_proof_axioms Tail.consistentAt
#assert_proof_axioms Tail.all
#print axioms Tail.consistentAt
#print axioms Tail.all
end EveningC.SerialCut
