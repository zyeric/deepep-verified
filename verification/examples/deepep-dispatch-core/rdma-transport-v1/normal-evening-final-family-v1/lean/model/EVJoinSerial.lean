import EVSourceSeparation

/-! Causal containment of the selected native coherence and
communication edges, and of the added inspection communication. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite

open CommVerify.EventGraph (Access Communication Execution)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Join
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat}

local notation "code0" => added z p (Join.guarded u h.cold p n) H
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "X0" => Join.witness z p

def Joined (z : Supplied u fit h done) (p : Posting v)
    (expose : z.source.g.E → Prop) : Carrier z p → Prop :=
  Sum.elim expose (fun _ => True)

/-- An inserted inspection has its own RF-to-cause theorem even when
the physical image of its writer is outside the exposed native subset. -/
theorem checkReadsFrom (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) (x : Checks p) :
    Y.cause (Y.readsFrom (.inr x)) (.inr x) := by
  have hit := Join.checkRead g.actual fixed0 g.binds g.run x
  rw [hit.source]
  exact hit.earlier

/-- Every native write coherence-later than this inspection's bound
source has a logical writer representative. Its reverse time direction
would contradict consistency at the recorded logical read. -/
theorem checkLaterCausal (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (x : Checks p) (w : z.source.g.E) (later : z.source.g.x.coherence (H x) w) :
    Y.cause (.inr x) (.inl w) := by
  obtain ⟨j, mapped, laterLogical⟩ := Join.laterWriter fixed0 g.binds g.run x w later
  have ok := g.run.exactRun.full.valid
  have rd : (sch).access x.val = .read := Join.checkReads u h.cold x
  have writes := ok.coherenceTyped laterLogical
  have wr : (sch).access j = .write := writes.2.1
  have same : (sch).addr x.val = (sch).addr j :=
    (ok.rfSameAddress rd).symm.trans writes.2.2
  have causal : (X0).cause x.val j := by
    rcases FieldOrder.writeReadOrder (_root_.W2.Stream.spans u.bytes h.cold p)
        wr rd same.symm with past | future
    · have reverse := (g.run.exactRun.directions j x.val
        ⟨same.symm, .inl ⟨wr, .inl rd⟩⟩).mpr past
      exact False.elim (ok.noCommunicationCycle reverse (.fromRead rd laterLogical))
    · exact (g.run.exactRun.directions x.val j ⟨same, .inr ⟨rd, wr⟩⟩).mpr future
  exact (g.actual.logical x.val j (.inr x) (.inl w) rfl mapped).mp causal

private theorem checkNotWrite (x : Checks p) :
    (code0).access (.inr x) ≠ Access.write := by
  change Access.read ≠ Access.write
  intro bad
  cases bad

/-- This statement is about the actual RF and coherence of Y on the
whole joined carrier. It has no native exposure or seriality premise. -/
theorem checkFromRead (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (x : Checks p) (w : Carrier z p)
    (later : Y.coherence (Y.readsFrom (.inr x)) w) : Y.cause (.inr x) w := by
  cases w with
  | inr y =>
    exact (checkNotWrite (H := H) y (g.actual.valid.coherenceTyped later).2.1).elim
  | inl b =>
    have hit := Join.checkRead g.actual fixed0 g.binds g.run x
    rw [hit.source] at later
    exact checkLaterCausal fixed0 g x b ((g.actual.physicalCo _ _).mp later)

theorem joinCoherence {expose : z.source.g.E → Prop} (g : Join.Recorded z p H Y)
    (co : ∀ i j, expose j → z.source.g.x.coherence i j → z.source.g.x.cause i j) :
    ∀ i j, Joined z p expose j → Y.coherence i j → Y.cause i j := by
  intro i j seen edge
  cases j with
  | inr y =>
    exact (checkNotWrite (H := H) y (g.actual.valid.coherenceTyped edge).2.1).elim
  | inl b =>
    cases i with
    | inr x =>
      exact (checkNotWrite (H := H) x (g.actual.valid.coherenceTyped edge).1).elim
    | inl a =>
      exact (g.actual.physical a b).mpr (co a b seen ((g.actual.physicalCo a b).mp edge))

private theorem liftedReadsFrom {expose : z.source.g.E → Prop}
    (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (comm : ∀ i j, expose i → expose j →
      Communication z.source.g.p z.source.g.x i j → z.source.g.x.cause i j)
    (r : Carrier z p) (sourceSeen : Joined z p expose (Y.readsFrom r))
    (readSeen : Joined z p expose r) (rd : (code0).access r = .read) :
    Y.cause (Y.readsFrom r) r := by
  cases r with
  | inr x => exact checkReadsFrom fixed0 g x
  | inl a =>
    rw [(g.actual.physicalData a).1] at sourceSeen ⊢
    exact (g.actual.physical _ a).mpr (comm _ a sourceSeen readSeen (.readsFrom rd))

private theorem liftedFromRead {expose : z.source.g.E → Prop}
    (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (comm : ∀ i j, expose i → expose j →
      Communication z.source.g.p z.source.g.x i j → z.source.g.x.cause i j)
    (r w : Carrier z p) (readSeen : Joined z p expose r) (writeSeen : Joined z p expose w)
    (rd : (code0).access r = .read) (later : Y.coherence (Y.readsFrom r) w) :
    Y.cause r w := by
  cases r with
  | inr x => exact checkFromRead fixed0 g x w later
  | inl a =>
    cases w with
    | inr y =>
      exact (checkNotWrite (H := H) y (g.actual.valid.coherenceTyped later).2.1).elim
    | inl b =>
      rw [(g.actual.physicalData a).1] at later
      have nativeLater := (g.actual.physicalCo _ b).mp later
      exact (g.actual.physical a b).mpr (comm a b readSeen writeSeen (.fromRead rd nativeLater))

theorem joinSerial {expose : z.source.g.E → Prop}
    (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (co : ∀ i j, expose j → z.source.g.x.coherence i j → z.source.g.x.cause i j)
    (comm : ∀ i j, expose i → expose j →
      Communication z.source.g.p z.source.g.x i j → z.source.g.x.cause i j) :
    (∀ i j, Joined z p expose j → Y.coherence i j → Y.cause i j) ∧
    (∀ i j, Joined z p expose i → Joined z p expose j →
      Communication code0 Y i j → Y.cause i j) := by
  refine ⟨joinCoherence g co, ?_⟩
  intro i j seenI seenJ edge
  revert seenI seenJ
  cases edge with
  | readsFrom rd =>
    intro seenI seenJ
    exact liftedReadsFrom fixed0 g comm _ seenI seenJ rd
  | fromRead rd later =>
    intro seenI seenJ
    exact liftedFromRead fixed0 g comm _ _ seenI seenJ rd later

#assert_proof_axioms checkReadsFrom
#assert_proof_axioms checkLaterCausal
#assert_proof_axioms checkFromRead
#assert_proof_axioms joinCoherence
#assert_proof_axioms joinSerial
#print axioms checkFromRead
#print axioms joinSerial
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
