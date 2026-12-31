namespace CommVerify.EventGraph

inductive Access where
  | read
  | write
  | other
  deriving DecidableEq

/-- Event metadata of a fixed projection. An address names one exact, uniform-sized cell.
`scopeCompatible` supplies the mutual scope/proxy requirement for direct synchronization.
`initializes` identifies writes representing the memory supplied at entry. -/
structure Program (Event : Type u) (Address : Type v) (Value : Type w) where
  access : Event → Access
  address : Event → Address
  writeValue : Event → Value
  programOrder : Event → Event → Prop
  release : Event → Prop
  acquire : Event → Prop
  scopeCompatible : Event → Event → Prop
  initializes : Event → Prop

/-- Candidate observations and orders. `readsFrom` and `readValue` are used only for reads. -/
structure Execution (Event : Type u) (Value : Type v) where
  readsFrom : Event → Event
  readValue : Event → Value
  coherence : Event → Event → Prop
  cause : Event → Event → Prop

/-- The two orientations of read/write communication used by PTX causality (§8.10.6). -/
inductive Communication {Event : Type u} {Address : Type v} {Value : Type w}
    (program : Program Event Address Value) (execution : Execution Event Value) :
    Event → Event → Prop where
  | readsFrom {r} : program.access r = .read → Communication program execution
      (execution.readsFrom r) r
  | fromRead {r w} : program.access r = .read →
      execution.coherence (execution.readsFrom r) w → Communication program execution r w

/-- A direct release/acquire and same-proxy fragment. The fields state the model;
instantiations must establish the correspondence between this fragment and their implementation. -/
structure Consistent {Event : Type u} {Address : Type v} {Value : Type w}
    (program : Program Event Address Value) (execution : Execution Event Value) : Prop where
  rfIsWrite : ∀ {r}, program.access r = .read → program.access (execution.readsFrom r) = .write
  rfSameAddress : ∀ {r}, program.access r = .read →
    program.address (execution.readsFrom r) = program.address r
  valueAgreement : ∀ {r}, program.access r = .read →
    execution.readValue r = program.writeValue (execution.readsFrom r)
  programOrderCausal : ∀ {a b}, program.programOrder a b → execution.cause a b
  directSyncCausal : ∀ {r}, program.access r = .read →
    program.release (execution.readsFrom r) → program.acquire r →
    program.scopeCompatible (execution.readsFrom r) r → execution.cause (execution.readsFrom r) r
  causeTrans : ∀ {a b c}, execution.cause a b → execution.cause b c → execution.cause a c
  causeIrrefl : ∀ a, ¬ execution.cause a a
  coherenceTyped : ∀ {a b}, execution.coherence a b →
    program.access a = .write ∧ program.access b = .write ∧ program.address a = program.address b
  coherenceTrans : ∀ {a b c}, execution.coherence a b → execution.coherence b c →
    execution.coherence a c
  coherenceIrrefl : ∀ a, ¬ execution.coherence a a
  coherenceTotal : ∀ {a b}, program.access a = .write → program.access b = .write →
    program.address a = program.address b → a ≠ b →
    execution.coherence a b ∨ execution.coherence b a
  causalWritesCoherent : ∀ {a b}, program.access a = .write → program.access b = .write →
    program.address a = program.address b → execution.cause a b → execution.coherence a b
  initializationCoherent : ∀ {a b}, program.access a = .write → program.access b = .write →
    program.address a = program.address b → program.initializes a → ¬ program.initializes b →
    execution.coherence a b
  noCommunicationCycle : ∀ {a b}, execution.cause a b → ¬ Communication program execution b a

variable {Event : Type u} {Address : Type v} {Value : Type w}
  {program : Program Event Address Value} {execution : Execution Event Value}

/-- An observed release orders preceding and following local operations. The release is
the actual RF source, which need not be the first release acceptable to the polling guard. -/
theorem Consistent.handoff (h : Consistent program execution) {before signal observe after : Event}
    (hRead : program.access observe = .read) (hRF : execution.readsFrom observe = signal)
    (hRelease : program.release signal) (hAcquire : program.acquire observe)
    (hScope : program.scopeCompatible signal observe)
    (hBefore : program.programOrder before signal) (hAfter : program.programOrder observe after) :
    execution.cause before after := by
  have hSync : execution.cause signal observe := by
    subst signal
    exact h.directSyncCausal hRead hRelease hAcquire hScope
  exact h.causeTrans (h.programOrderCausal hBefore)
    (h.causeTrans hSync (h.programOrderCausal hAfter))

theorem Consistent.noFutureSource (h : Consistent program execution) {r w : Event}
    (hRead : program.access r = .read) (hFuture : execution.cause r w) :
    execution.readsFrom r ≠ w := by
  intro hRF
  subst w
  exact h.noCommunicationCycle hFuture (.readsFrom hRead)

theorem Consistent.noOlderSource (h : Consistent program execution) {r w : Event}
    (hRead : program.access r = .read) (hAfter : execution.cause w r) :
    ¬ execution.coherence (execution.readsFrom r) w := by
  intro hCoherence
  exact h.noCommunicationCycle hAfter (.fromRead hRead hCoherence)

/-- Select the source at a read ordered after the intended write and before every newer
candidate. The caller discharges candidate coverage using the actual writes to the cell. -/
theorem Consistent.readsFromUnique (h : Consistent program execution) {r intended : Event}
    (hRead : program.access r = .read) (hAfter : execution.cause intended r)
    (hCandidates : ∀ w, program.access w = .write → program.address w = program.address r →
      w = intended ∨ execution.coherence w intended ∨ execution.cause r w) :
    execution.readsFrom r = intended := by
  rcases hCandidates (execution.readsFrom r) (h.rfIsWrite hRead) (h.rfSameAddress hRead) with
    hIntended | hOlder | hNewer
  · exact hIntended
  · exact False.elim (h.noOlderSource hRead hAfter hOlder)
  · exact False.elim (h.noFutureSource hRead hNewer rfl)

end CommVerify.EventGraph
