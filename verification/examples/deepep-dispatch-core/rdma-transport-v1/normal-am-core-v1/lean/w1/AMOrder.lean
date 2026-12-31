import ECSerialCut
import W2Mask

/-! Local conflicts suffice to reuse clocked read-source proofs.
The auxiliary cause can be changed without changing a single actual
RF edge, read value or coherence edge. Causal closure of the original
execution is a separate property. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {E A V : Type} {P : Program E A V} {X : Execution E V}
  {R T : E → E → Prop}

def ordered (P : Program E A V) (R : E → E → Prop) : Program E A V :=
  { P with programOrder := R }

def recause (X : Execution E V) (T : E → E → Prop) : Execution E V :=
  { X with cause := T }

def conflict (P : Program E A V) (i j : E) :=
  P.address i = P.address j ∧
    ((P.access i = .write ∧ (P.access j = .read ∨ P.access j = .write)) ∨
     (P.access i = .read ∧ P.access j = .write))

def localOrder (P : Program E A V) (i j : E) :=
  P.programOrder i j ∧ conflict P i j

def Covers (P : Program E A V) (R : E → E → Prop) :=
  ∀ i j, localOrder P i j → R i j

theorem local_covers (P : Program E A V) : Covers P (localOrder P) :=
  fun _ _ h => h

structure Clocked (P : Program E A V) : Prop where
  trans : ∀ {i j k}, P.programOrder i j → P.programOrder j k → P.programOrder i k
  irrefl : ∀ i, ¬ P.programOrder i i
  noRelease : ∀ i, ¬ P.release i

theorem Clocked.serial (s : EveningC.SerialCut.Schedule E A) :
    Clocked (EveningC.SerialCut.program s) where
  trans a b := EveningC.SerialCut.trans a b
  irrefl i := EveningC.SerialCut.irrefl (s.time i)
  noRelease _ h := h

theorem Clocked.mask (clk : Clocked P) (s : E → Prop) :
    Clocked (_root_.W2.Mask.program P s) where
  trans a b := ⟨a.1,b.2.1,clk.trans a.2.2 b.2.2⟩
  irrefl i h := clk.irrefl i h.2.2
  noRelease i h := clk.noRelease i h.2

def restricted (R : E → E → Prop) (s : E → Prop) (i j : E) :=
  s i ∧ s j ∧ R i j

theorem ordered_mask (P : Program E A V) (R : E → E → Prop) (s : E → Prop) :
    _root_.W2.Mask.program (ordered P R) s =
    ordered (_root_.W2.Mask.program P s) (restricted R s) := rfl

theorem Covers.mask (cov : Covers P R) (s : E → Prop) :
    Covers (_root_.W2.Mask.program P s) (restricted R s) := by
  rintro i j ⟨⟨a,b,po⟩,eq,pair⟩
  refine ⟨a,b,cov i j ⟨po,eq,?_⟩⟩
  rcases pair with ⟨wi,rj|wj⟩ | ⟨ri,wj⟩
  · exact .inl ⟨(_root_.W2.Mask.wr.mp wi).2,.inl (_root_.W2.Mask.rd.mp rj).2⟩
  · exact .inl ⟨(_root_.W2.Mask.wr.mp wi).2,.inr (_root_.W2.Mask.wr.mp wj).2⟩
  exact .inr ⟨(_root_.W2.Mask.rd.mp ri).2,(_root_.W2.Mask.wr.mp wj).2⟩

theorem local_mask (P : Program E A V) (s : E → Prop) :
    restricted (localOrder P) s = localOrder (_root_.W2.Mask.program P s) := by
  funext i j
  apply propext
  refine ⟨?_,(local_covers P).mask s i j⟩
  rintro ⟨a,b,po,eq,pair⟩
  refine ⟨⟨a,b,po⟩,eq,?_⟩
  rcases pair with ⟨wi,rj|wj⟩ | ⟨ri,wj⟩
  · exact .inl ⟨_root_.W2.Mask.wr.mpr ⟨a,wi⟩,.inl (_root_.W2.Mask.rd.mpr ⟨b,rj⟩)⟩
  · exact .inl ⟨_root_.W2.Mask.wr.mpr ⟨a,wi⟩,.inr (_root_.W2.Mask.wr.mpr ⟨b,wj⟩)⟩
  exact .inr ⟨_root_.W2.Mask.rd.mpr ⟨a,ri⟩,_root_.W2.Mask.wr.mpr ⟨b,wj⟩⟩

/-- A reversed communication edge always touches a single cell, with
a write at exactly one endpoint. -/
theorem communication_conflict (ok : Consistent P X) {i j : E}
    (comm : Communication P X j i) : conflict P i j := by
  cases comm with
  | readsFrom rd => exact ⟨(ok.rfSameAddress rd).symm,.inr ⟨rd,ok.rfIsWrite rd⟩⟩
  | fromRead rd co =>
    have pair := ok.coherenceTyped co
    exact ⟨pair.2.2.symm.trans (ok.rfSameAddress rd),.inl ⟨pair.2.1,.inl rd⟩⟩

/-- Changing only PO and cause has no effect on communication. -/
theorem communication_iff (P : Program E A V) (X : Execution E V)
    (R T : E → E → Prop) (i j : E) :
    Communication (ordered P R) (recause X T) i j ↔ Communication P X i j := by
  constructor
  · intro h
    cases h with
    | readsFrom rd => exact .readsFrom rd
    | fromRead rd co => exact .fromRead rd co
  intro h
  cases h with
  | readsFrom rd => exact .readsFrom rd
  | fromRead rd co => exact .fromRead rd co

/-- Each new cause between potentially conflicting events must already
be justified. Other extra causes may change, subject to strictness,
program order and synchronization. -/
theorem revise {S : E → E → Prop} (ok : Consistent (ordered P R) X)
    (po : ∀ i j, S i j → T i j)
    (sync : ∀ r, P.access r = .read → P.release (X.readsFrom r) → P.acquire r →
      P.scopeCompatible (X.readsFrom r) r → T (X.readsFrom r) r)
    (trans : ∀ {i j k}, T i j → T j k → T i k) (irr : ∀ i, ¬ T i i)
    (back : ∀ i j, T i j → conflict P i j → X.cause i j) :
    Consistent (ordered P S) (recause X T) := by
  constructor
  · exact ok.rfIsWrite
  · exact ok.rfSameAddress
  · exact ok.valueAgreement
  · exact fun h => po _ _ h
  · exact fun h => sync _ h
  · exact trans
  · exact irr
  · exact ok.coherenceTyped
  · exact ok.coherenceTrans
  · exact ok.coherenceIrrefl
  · exact ok.coherenceTotal
  · intro i j wi wj eq edge
    exact ok.causalWritesCoherent wi wj eq
      (back i j edge ⟨eq,.inl ⟨wi,.inr wj⟩⟩)
  · exact ok.initializationCoherent
  intro i j edge comm
  have old : Communication (ordered P R) X j i :=
    (communication_iff (ordered P R) X S T j i).mp comm
  exact ok.noCommunicationCycle (back i j edge (communication_conflict ok old)) old

theorem weaken (sub : ∀ i j, R i j → P.programOrder i j) (ok : Consistent P X) :
    Consistent (ordered P R) X :=
  revise (P := P) (R := P.programOrder) (S := R) (T := X.cause) ok
    (fun _ _ h => ok.programOrderCausal (sub _ _ h))
    (fun r => ok.directSyncCausal (r := r)) ok.causeTrans ok.causeIrrefl (fun _ _ h _ => h)

theorem recause_ok (ok : Consistent (ordered P R) X)
    (po : ∀ i j, R i j → T i j)
    (sync : ∀ i j, X.cause i j → P.address i = P.address j → T i j)
    (trans : ∀ {i j k}, T i j → T j k → T i k) (irr : ∀ i, ¬ T i i)
    (back : ∀ i j, T i j → conflict P i j → X.cause i j) :
    Consistent (ordered P R) (recause X T) :=
  revise ok po (fun _ rd rel acq sc =>
    sync _ _ (ok.directSyncCausal rd rel acq sc) (ok.rfSameAddress rd)) trans irr back

def trim (P : Program E A V) (X : Execution E V) :=
  recause X (fun i j => X.cause i j ∧ P.address i = P.address j)

theorem trim_ok (ok : Consistent P X) :
    Consistent (ordered P (localOrder P)) (trim P X) := by
  apply recause_ok (P := P) (R := localOrder P)
    (T := fun i j => X.cause i j ∧ P.address i = P.address j)
    (weaken (P := P) (R := localOrder P) (fun _ _ h => h.1) ok)
  · exact fun _ _ h => ⟨ok.programOrderCausal h.1,h.2.1⟩
  · exact fun _ _ h eq => ⟨h,eq⟩
  · exact fun a b => ⟨ok.causeTrans a.1 b.1,a.2.trans b.2⟩
  · exact fun i h => ok.causeIrrefl i h.1
  exact fun _ _ h _ => h.1

def liftSerial (P : Program E A V) (X : Execution E V) :=
  recause X P.programOrder

/-- Indirect causal paths suffice as well as direct PO edges. -/
theorem restore_cause (clk : Clocked P) (cov : Covers P X.cause)
    (ok : Consistent (ordered P R) X) : Consistent P (liftSerial P X) :=
  revise (P := P) (R := R) (S := P.programOrder) (T := P.programOrder) ok
    (fun _ _ h => h) (fun _ _ rel _ _ => (clk.noRelease _ rel).elim)
    clk.trans clk.irrefl (fun i j h c => cov i j ⟨h,c⟩)

theorem Covers.causal (cov : Covers P R) (ok : Consistent (ordered P R) X) :
    Covers P X.cause := fun i j h => ok.programOrderCausal (cov i j h)

theorem restore (clk : Clocked P) (cov : Covers P R) (ok : Consistent (ordered P R) X) :
    Consistent P (liftSerial P X) :=
  restore_cause clk (cov.causal ok) ok

theorem lift_mask (P : Program E A V) (X : Execution E V) (s : E → Prop) :
    _root_.W2.Mask.execution (liftSerial P X) s =
    liftSerial (_root_.W2.Mask.program P s) (_root_.W2.Mask.execution X s) := rfl

/-- At every set of events, consistency of the actual restricted
execution is equivalent to consistency of its clocked auxiliary.
No past-closure claim is needed for this equivalence. -/
theorem restriction_iff (clk : Clocked P) (cov : Covers P R)
    (ok : Consistent (ordered P R) X) (s : E → Prop) :
    Consistent (_root_.W2.Mask.program (ordered P R) s) (_root_.W2.Mask.execution X s) ↔
    Consistent (_root_.W2.Mask.program P s) (_root_.W2.Mask.execution (liftSerial P X) s) :=
  (_root_.W2.Mask.exactRestriction (s := s) ok).trans
    (_root_.W2.Mask.exactRestriction (s := s) (restore clk cov ok)).symm

#assert_proof_axioms local_covers
#assert_proof_axioms Clocked.serial
#assert_proof_axioms Clocked.mask
#assert_proof_axioms ordered_mask
#assert_proof_axioms Covers.mask
#assert_proof_axioms local_mask
#assert_proof_axioms communication_conflict
#assert_proof_axioms communication_iff
#assert_proof_axioms revise
#assert_proof_axioms weaken
#assert_proof_axioms recause_ok
#assert_proof_axioms trim_ok
#assert_proof_axioms restore_cause
#assert_proof_axioms Covers.causal
#assert_proof_axioms restore
#assert_proof_axioms lift_mask
#assert_proof_axioms restriction_iff
#print axioms restore
end Q1.Progress.Output.Dispatch.Late.Night.AM
