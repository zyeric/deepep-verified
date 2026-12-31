import CommVerify.EventGraph
import CommVerify.ProofAudit

/-! Access and edge restriction of one execution. Inactive events have
no access, PO, cause or coherence. Values at inactive locations and RF on
nonreads are uninterpreted, just as in EventGraph. -/
namespace W2.Mask
open CommVerify.EventGraph
open scoped Classical

variable {E A V : Type} {P : Program E A V} {X : Execution E V}
    {s t : E → Prop} {r i j : E}

noncomputable def program (P : Program E A V) (s : E → Prop) : Program E A V :=
  { P with access := fun e => if s e then P.access e else .other
           programOrder := fun i j => s i ∧ s j ∧ P.programOrder i j
           initializes := fun e => s e ∧ P.initializes e
           release := fun e => s e ∧ P.release e
           acquire := fun e => s e ∧ P.acquire e
           scopeCompatible := fun i j => s i ∧ s j ∧ P.scopeCompatible i j }

def execution (X : Execution E V) (s : E → Prop) : Execution E V :=
  { X with cause := fun i j => s i ∧ s j ∧ X.cause i j
           coherence := fun i j => s i ∧ s j ∧ X.coherence i j }

theorem rd : (program P s).access r = .read ↔ s r ∧ P.access r = .read := by
  by_cases h : s r <;> simp [program,h]

theorem wr : (program P s).access i = .write ↔ s i ∧ P.access i = .write := by
  by_cases h : s i <;> simp [program,h]

def Backed (P : Program E A V) (X : Execution E V) (s : E → Prop) : Prop :=
  ∀ r, s r → P.access r = .read → s (X.readsFrom r)

def Past (X : Execution E V) (s : E → Prop) : Prop :=
  ∀ i j, X.cause i j → s j → s i

theorem exactRestriction (ok : Consistent P X) :
    Consistent (program P s) (execution X s) ↔ Backed P X s := by
  constructor
  · exact fun check r live get => (wr.mp (check.rfIsWrite (rd.mpr ⟨live,get⟩))).1
  intro h
  constructor
  · intro r read
    obtain ⟨live,get⟩ := rd.mp read
    exact wr.mpr ⟨h r live get,ok.rfIsWrite get⟩
  · exact fun read => ok.rfSameAddress (rd.mp read).2
  · exact fun read => ok.valueAgreement (rd.mp read).2
  · exact fun po => ⟨po.1,po.2.1,ok.programOrderCausal po.2.2⟩
  · exact fun get rel acq sc =>
      ⟨rel.1,acq.1,ok.directSyncCausal (rd.mp get).2 rel.2 acq.2 sc.2.2⟩
  · exact fun l k => ⟨l.1,k.2.1,ok.causeTrans l.2.2 k.2.2⟩
  · exact fun e a => ok.causeIrrefl e a.2.2
  · intro i j co
    obtain ⟨wi,wj,eq⟩ := ok.coherenceTyped co.2.2
    exact ⟨wr.mpr ⟨co.1,wi⟩,wr.mpr ⟨co.2.1,wj⟩,eq⟩
  · exact fun l k => ⟨l.1,k.2.1,ok.coherenceTrans l.2.2 k.2.2⟩
  · exact fun e a => ok.coherenceIrrefl e a.2.2
  · intro i j wi wj eq ne
    obtain ⟨a,u⟩ := wr.mp wi
    obtain ⟨b,v⟩ := wr.mp wj
    exact (ok.coherenceTotal u v eq ne).imp (fun c => ⟨a,b,c⟩) (fun c => ⟨b,a,c⟩)
  · exact fun wi wj eq edge => ⟨edge.1,edge.2.1,ok.causalWritesCoherent
      (wr.mp wi).2 (wr.mp wj).2 eq edge.2.2⟩
  · intro i j wi wj eq init other
    obtain ⟨b,v⟩ := wr.mp wj
    exact ⟨init.1,b,ok.initializationCoherent (wr.mp wi).2 v eq init.2 (fun a => other ⟨b,a⟩)⟩
  · intro i j edge comm
    apply ok.noCommunicationCycle edge.2.2
    cases comm with
    | readsFrom read => exact .readsFrom (rd.mp read).2
    | fromRead read co => exact .fromRead (rd.mp read).2 co.2.2

/-- Equality on full structures, including both orders and all synchronization
fields. Projecting through an intermediate cut is path independent. -/
theorem nested (P : Program E A V) (X : Execution E V) (le : ∀ e, s e → t e) :
    program (program P t) s = program P s ∧
    execution (execution X t) s = execution X s := by
  have atOne (e : E) (a : Prop) : (s e ∧ t e ∧ a) = (s e ∧ a) :=
    propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,le e h.1,h.2⟩⟩
  have atTwo (a b : E) (p : Prop) :
      (s a ∧ s b ∧ t a ∧ t b ∧ p) = (s a ∧ s b ∧ p) :=
    propext ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩,
      fun h => ⟨h.1,h.2.1,le a h.1,le b h.2.1,h.2.2⟩⟩
  have acc : (fun e => if s e then (if t e then P.access e else .other) else .other) =
      (fun e => if s e then P.access e else .other) := by
    funext e
    by_cases h : s e
    · simp [h,le e h]
    · simp [h]
  simp only [program,execution,atOne,atTwo,acc,and_self]

#assert_proof_axioms rd
#assert_proof_axioms wr
#assert_proof_axioms exactRestriction
#assert_proof_axioms nested
end W2.Mask
