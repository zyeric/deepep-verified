import O1EndToEnd

/-! A read of the dense result is a separate event, indexed by reader, row
and field. The device fetch and the host observer need not be the same
event. No host payload or payload RF is supplied by these interfaces. -/
namespace Q1.Progress.Output.DHost
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open Direct (Row Map Bytes Binding)

abbrev Host (E : Type) := R → Nat → F → E

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {a : Bytes B d} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A} {host : Host E} {x : Row v d n} {f : F}

abbrev sample (host : Host E) (x : Row v d n) (f : F) :=
  host x.r (x.item.row B d x.r) f

structure Cell (P : Program E A Nat) (m : Map v d n E A) (host : Host E)
    (x : Row v d n) (f : F) : Prop where
  read : P.access (sample host x f) = .read
  address : P.address (sample host x f) = m.addr (Direct.cell x (.output f))

/-- No later write to an active output cell. Initialization and all
other older stores are included in this quantification. -/
def Covers (P : Program E A Nat) (X : Execution E Nat) (m : Map v d n E A)
    (x : Row v d n) (f : F) :=
  ∀ w, P.access w = .write → P.address w = m.addr (Direct.cell x (.output f)) →
    w = m.writer x (.output f) ∨ X.coherence w (m.writer x (.output f))

structure Observed (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) (host : Host E) (x : Row v d n) (f : F) : Prop where
  source : X.readsFrom (sample host x f) = m.writer x (.output f)
  value : X.readValue (sample host x f) = P.writeValue (m.writer x (.output f))

/-- A field-specific alternative allows later writes, but an actual
causal edge to every potentially newer conflicting store is then needed. -/
theorem currentAt (ok : Consistent P X) (aligned : Cell P m host x f)
    (ready : X.cause (m.writer x (.output f)) (sample host x f))
    (cover : ∀ w, P.access w = .write → P.address w = m.addr (Direct.cell x (.output f)) →
      w = m.writer x (.output f) ∨ X.coherence w (m.writer x (.output f)) ∨
        X.cause (sample host x f) w) :
    Observed P X m host x f := by
  have rf := ok.readsFromUnique aligned.read ready
    (fun w wr loc => cover w wr (loc.trans aligned.address))
  exact ⟨rf,(ok.valueAgreement aligned.read).trans (congrArg P.writeValue rf)⟩

theorem current (ok : Consistent P X) (aligned : Cell P m host x f)
    (ready : X.cause (m.writer x (.output f)) (sample host x f)) (cover : Covers P X m x f) :
    Observed P X m host x f := by
  apply currentAt ok aligned ready
  intro w wr loc
  exact (cover w wr loc).imp_right Or.inl

/-- Only the completion signal is recognized by value. A reused completion
code on another candidate writer does not meet this requirement. -/
structure Receipt (P : Program E A Nat) (X : Execution E Nat)
    (signal wait : E) (code : Nat) : Prop where
  read : P.access wait = .read
  seen : X.readValue wait = code
  identify : ∀ w, P.access w = .write → P.address w = P.address wait →
    P.writeValue w = code → w = signal
  release : P.release signal
  acquire : P.acquire wait
  scope : P.scopeCompatible signal wait

variable {signal wait : E} {code : Nat}

theorem Receipt.source (h : Receipt P X signal wait code) (ok : Consistent P X) :
    X.readsFrom wait = signal :=
  h.identify _ (ok.rfIsWrite h.read) (ok.rfSameAddress h.read)
    ((ok.valueAgreement h.read).symm.trans h.seen)

theorem Receipt.link (h : Receipt P X signal wait code) (ok : Consistent P X)
    {i j : E} (publish : P.programOrder i signal) (after : P.programOrder wait j) :
    Direct.Link P X i j :=
  .synchronize publish h.read (h.source ok) h.release h.acquire h.scope after

structure Reader (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) (host : Host E) : Prop where
  cell : ∀ x f, Cell P m host x f
  sync : ∀ x f, Direct.Link P X (m.writer x (.output f)) (sample host x f)

/-- One recognized completion signal may cover many rows. Its placement
after every covered store is an obligation, not a consequence of Done. -/
theorem receiptReader (ok : Consistent P X)
    (aligned : ∀ x f, Cell P m host x f) (ack : Receipt P X signal wait code)
    (publish : ∀ x f, P.programOrder (m.writer x (.output f)) signal)
    (after : ∀ (x : Row v d n) f, P.programOrder wait (sample host x f)) : Reader P X m host :=
  ⟨aligned,fun x f => ack.link ok (publish x f) (after x f)⟩

/-- Uniqueness by output address, independent of the observed values. -/
theorem planeCovers (ok : Consistent P X) (plane : Direct.Plane P m (.output f))
    (x : Row v d n) : Covers P X m x f := by
  intro w wr loc
  rcases plane.cover x w wr loc with init|⟨y,eq,rfl⟩
  · exact .inr (ok.initializationCoherent wr (plane.writer x)
      (loc.trans (plane.store x).symm) init (plane.regular x))
  · exact .inl (congrArg (fun z => m.writer z (.output f)) (Direct.rowUnique f eq))

/-- The existing output-writer inventory suffices across all channels.
Proof uses the actual scatter positions, not equality of stored bytes. -/
theorem covers (h : Binding v n a P X m) (x : Row v d n) (f : F) :
    Covers P X m x f :=
  planeCovers h.ok (h.cells.layout h.ok (h.edges.ordered h.cold h.ok) h.operations (.output f)) x

/-- A readback-only extension does not require a full transfer graph.
The client supplies the actual output writers and all their competitors. -/
structure Inventory (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) : Prop where
  ok : Consistent P X
  write : ∀ x f, P.access (m.writer x (.output f)) = .write
  store : ∀ x f, P.address (m.writer x (.output f)) = m.addr (Direct.cell x (.output f))
  cover : ∀ x f, Covers P X m x f

theorem inventory (h : Binding v n a P X m) : Inventory P X m :=
  ⟨h.ok,h.cells.emit,fun x f => (h.prefix x).written f,covers h⟩

/-- A handoff from the *device fetch* is also sufficient if that is
where the implementation places its completion edge. -/
theorem afterFetch (h : Binding v n a P X m) (aligned : ∀ x f, Cell P m host x f)
    (follow : ∀ x f, Direct.Link P X (m.read x (.output f)) (sample host x f)) :
    Reader P X m host := by
  refine ⟨aligned,?_⟩
  intro x f
  obtain ⟨i,path⟩ := line h.cold x.actual
  exact .trans (h.edges.supply x i path (.output f)) (follow x f)

structure Seen (X : Execution E Nat) (m : Map v d n E A) (host : Host E)
    (a : Bytes B d) (x : Row v d n) (f : F) : Prop where
  source : X.readsFrom (sample host x f) = m.writer x (.output f)
  same : X.readValue (sample host x f) = X.readValue (m.read x (.output f))
  value : X.readValue (sample host x f) = a.value x f

theorem see (h : Binding v n a P X m) (reader : Reader P X m host)
    (x : Row v d n) (f : F) : Seen X m host a x f := by
  have obs := current h.ok (reader.cell x f) ((reader.sync x f).cause h.ok) (covers h x f)
  have device := (h.prefix x).values
  have same := obs.value.trans ((h.ok.valueAgreement (h.cells.fetch x f)).trans
    (congrArg P.writeValue (device.source (.output f)))).symm
  exact ⟨obs.source,same,same.trans (device.output f)⟩

#assert_proof_axioms currentAt
#assert_proof_axioms current
#assert_proof_axioms Receipt.source
#assert_proof_axioms Receipt.link
#assert_proof_axioms receiptReader
#assert_proof_axioms planeCovers
#assert_proof_axioms covers
#assert_proof_axioms inventory
#assert_proof_axioms afterFetch
#assert_proof_axioms see
#print axioms currentAt
#print axioms current
#print axioms Receipt.source
#print axioms Receipt.link
#print axioms receiptReader
#print axioms planeCovers
#print axioms covers
#print axioms inventory
#print axioms afterFetch
#print axioms see
end Q1.Progress.Output.DHost
