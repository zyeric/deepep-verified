import CommVerify.EventGraph
import CommVerify.ProofAudit
import N9P1Archive

open CommVerify.EventGraph

namespace N9.FourCredit

/- The eight-event snapshot is shared with cases.snapshot. Two initial
   writes precede a q4 read, its receiver join/head, the issuer poll/issue,
   and a q8 destination-effect token. The local async bridges are explicit
   abstraction premises. This is not a complete PTX memory model. -/
abbrev Event := Fin 8
abbrev oldWrite : Event := 0
abbrev headInit : Event := 1
abbrev use : Event := 2
abbrev joined : Event := 3
abbrev head : Event := 4
abbrev poll : Event := 5
abbrev issue : Event := 6
abbrev newWrite : Event := 7

def localOrder (a b : Event) : Prop :=
  (use ≤ a ∧ a < b ∧ b ≤ head) ∨ (poll ≤ a ∧ a < b)

def program (strong : Bool) : Program Event (Nat × Nat × Nat) Nat where
  access e := if e = use ∨ e = poll then .read else
    if e = joined ∨ e = issue then .other else .write
  address e := if e = oldWrite ∨ e = use ∨ e = newWrite then (7,528,1) else (0,18588,4)
  writeValue e := if e = newWrite then 1 else if e = head then 6 else 0
  programOrder := localOrder
  release e := e = head ∧ strong = true
  acquire e := e = poll ∧ strong = true
  scopeCompatible a b := a = head ∧ b = poll
  initializes e := e = oldWrite ∨ e = headInit

def base (a b : Event) : Prop :=
  localOrder a b ∨
  (a = oldWrite ∧ (b = use ∨ b = joined ∨ b = head ∨ b = newWrite)) ∨
  (a = headInit ∧ (b = head ∨ b = poll ∨ b = issue ∨ b = newWrite))

def execution (strong future : Bool) : Execution Event Nat where
  readsFrom e := if e = poll then head else if future then newWrite else oldWrite
  readValue e := if e = poll then 6 else if future then 1 else 0
  coherence a b := (a = oldWrite ∧ b = newWrite) ∨ (a = headInit ∧ b = head)
  cause a b := if strong then a < b else base a b

set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

/-- The unchanged shared Lean graph permits the future source when no
    synchronizes edge connects head to poll. Python's base+RF acyclicity
    rejects this same assignment before checking its ordering property. -/
theorem weak_future_consistent : Consistent (program false) (execution false true) := by
  have noRF : ∀ r, (program false).access r = .read →
      ¬ (execution false true).cause r ((execution false true).readsFrom r) := by
    dsimp only [program,execution,base,localOrder]
    decide +kernel
  have noFR : ∀ r w, (program false).access r = .read →
      (execution false true).coherence ((execution false true).readsFrom r) w →
      ¬ (execution false true).cause w r := by
    dsimp only [program,execution,base,localOrder]
    decide +kernel
  constructor
  case noCommunicationCycle =>
    intro a b caus comm
    cases comm with
    | readsFrom read => exact noRF _ read caus
    | fromRead read co => exact noFR _ _ read co caus
  all_goals dsimp only [program,execution,base,localOrder]; decide +kernel

theorem weak_sources :
    (execution false true).readsFrom poll = head ∧
    (execution false true).readsFrom use = newWrite ∧
    (execution false true).readValue use = 1 ∧
    ¬ (execution false true).cause use newWrite := by
  dsimp only [program,execution,base,localOrder]
  decide +kernel

/-- Both direct patterns plus the two local bridges exclude a future
    source for every consistent graph, not only the constructed witness. -/
theorem strong_excludes {x : Execution Event Nat} (h : Consistent (program true) x)
    (actual : x.readsFrom poll = head) : x.readsFrom use ≠ newWrite := by
  have chain := h.handoff (observe := poll) (before := use) (signal := head) (after := newWrite)
    rfl actual (by dsimp [program]; decide) (by dsimp [program]; decide)
    (by dsimp [program]; decide) (by dsimp [program,localOrder]; decide)
    (by dsimp [program,localOrder]; decide)
  exact h.noFutureSource rfl chain

theorem strong_current_consistent : Consistent (program true) (execution true false) := by
  have noRF : ∀ r, (program true).access r = .read →
      ¬ (execution true false).cause r ((execution true false).readsFrom r) := by
    dsimp only [program,execution,base,localOrder]
    decide +kernel
  have noFR : ∀ r w, (program true).access r = .read →
      (execution true false).coherence ((execution true false).readsFrom r) w →
      ¬ (execution true false).cause w r := by
    dsimp only [program,execution,base,localOrder]
    decide +kernel
  constructor
  case noCommunicationCycle =>
    intro a b caus comm
    cases comm with
    | readsFrom read => exact noRF _ read caus
    | fromRead read co => exact noFR _ _ read co caus
  all_goals dsimp only [program,execution,base,localOrder]; decide +kernel

/-- These are exactly the three completion inequalities exposed by the
    shared returned_before_reuse constructor. No release/acquire premise.
    The variables are an assumed operational order embedding, not clocks. -/
theorem completion_before_reuse {readDone headRequest pollDone writeRequest : Nat}
    (reader : readDone < headRequest) (rf : headRequest ≤ pollDone)
    (issuer : pollDone < writeRequest) : readDone < writeRequest :=
  Nat.lt_trans (Nat.lt_of_lt_of_le reader rf) issuer

/-- Authentic physical data RF cannot finish before its source request.
    Supplying that separate realization rule contradicts a q8 source. -/
theorem future_source_impossible {readDone headRequest pollDone writeRequest : Nat}
    (reader : readDone < headRequest) (creditRF : headRequest ≤ pollDone)
    (issuer : pollDone < writeRequest) (dataRF : writeRequest ≤ readDone) : False :=
  (Nat.not_le_of_gt (completion_before_reuse reader creditRF issuer)) dataRF

/-- Removing any one of those completion/RF inequalities admits an
    order-coordinate countermodel with writeRequest ≤ readDone. -/
theorem each_completion_edge_needed :
    (∃ r h c w : Nat, h ≤ c ∧ c < w ∧ w ≤ r) ∧
    (∃ r h c w : Nat, r < h ∧ c < w ∧ w ≤ r) ∧
    (∃ r h c w : Nat, r < h ∧ h ≤ c ∧ w ≤ r) := by
  exact ⟨⟨8,1,2,3,by decide⟩, ⟨3,4,1,2,by decide⟩, ⟨1,2,3,0,by decide⟩⟩

theorem fixed_layout :
    (N9.P1.Archive.rows[0]?).map (fun r => r.writer) = some 0 ∧
    (N9.P1.Archive.rows[4]?).map (fun r => r.writer) = some 0 ∧
    (N9.P1.Archive.rows[8]?).map (fun r => r.writer) = some 0 ∧
    (N9.P1.Archive.rows[4]?).map (fun r => (r.metadataOffset,r.headStore,r.headPoll)) =
      some (528,18588,18588) ∧
    (N9.P1.Archive.rows[4]?).map (fun r => (r.issuer,r.receiver,r.pullBytes)) =
      some (224,480,528) ∧
    (N9.P1.Archive.metadata[4]?).map Prod.fst = some 0 ∧
    (N9.P1.Archive.metadata[8]?).map Prod.fst = some 1 := by decide +kernel

/-- The batch guard, with capacity four and chunk two, requires head≥2
    before q4 and head≥6 before q8. A sampled 3 is enough for q4; it does
    not mean the receiver has already read q4. -/
theorem batch_guard {tail cachedHead old : Nat}
    (wholeBatch : tail + 2 ≤ cachedHead + 4) (wrap : old + 4 ≤ tail) : old < cachedHead := by
  omega

theorem concrete_credits : 4+2 ≤ 3+4 ∧ 8+2 ≤ 6+4 ∧ 0 < 3 ∧ 4 < 6 := by decide

#assert_proof_axioms weak_future_consistent
#assert_proof_axioms weak_sources
#assert_proof_axioms strong_excludes
#assert_proof_axioms strong_current_consistent
#assert_proof_axioms completion_before_reuse
#assert_proof_axioms future_source_impossible
#assert_proof_axioms each_completion_edge_needed
#assert_proof_axioms fixed_layout
#assert_proof_axioms batch_guard
#assert_proof_axioms concrete_credits

end N9.FourCredit
