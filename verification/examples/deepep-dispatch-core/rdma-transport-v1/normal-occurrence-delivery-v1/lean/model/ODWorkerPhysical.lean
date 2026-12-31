import ODWorkerStep
import ProgressLayout
import ProgressHistory
import ForwarderBatchInvariant

namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Physical
open Q1.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def locate : Actor → Option Layout.Actor
  | (c, .sender s w) => some ⟨8 * s.val, 2 * c.val + 1, w.val⟩
  | (c, .senderCoord s) => some ⟨8 * s.val, 2 * c.val + 1, 7⟩
  | (c, .forwardCoord d) => some ⟨8 * d.val, 2 * c.val, 8⟩
  | (c, .forward d r) => some (Layout.producer c d r)
  | (c, .reader d r) => some (Layout.consumer c d r)
  | (_, .link ..) => none

def decode (p : Layout.Actor) : Option Actor :=
  if p.rank ≥ 16 ∨ p.block ≥ 4 then none
  else
    let c : D := Fin.ofNat 2 (p.block / 2)
    let d : D := Fin.ofNat 2 (p.rank / 8)
    if p.block % 2 = 0 then
      if p.rank % 8 = 0 then
        if p.warp < 8 then
          some (c, .forward d (Layout.reader c (Fin.ofNat 8 p.warp)))
        else if p.warp = 8 then some (c, .forwardCoord d) else none
      else none
    else if p.warp < 7 then
      if p.rank % 8 = 0 then some (c, .sender d (Fin.ofNat 7 p.warp))
      else none
    else if p.warp = 7 then
      if p.rank % 8 = 0 then some (c, .senderCoord d) else none
    else if 8 ≤ p.warp ∧ p.warp < 16 ∧
        Layout.receiver c (Fin.ofNat 8 (p.warp - 8)) = 0 then
      some (c, .reader d (Fin.ofNat 8 p.rank))
    else none

theorem roundTrip (c : D) (role : Role) :
    (locate (c,role)).bind decode =
      match role with
      | .link .. => none
      | _ => some (c,role) := by
  cases role <;> decide +revert +kernel

theorem decodeOfLocate {a : Actor} {p : Layout.Actor}
    (found : locate a = some p) : decode p = some a := by
  obtain ⟨c,r⟩ := a
  have pin := roundTrip c r
  rw [found] at pin
  cases r with
  | link d s => simp [locate] at found
  | _ => exact pin

theorem locationUnique {a b : Actor} {p : Layout.Actor}
    (left : locate a = some p) (right : locate b = some p) : a = b :=
  Option.some.inj ((decodeOfLocate left).symm.trans (decodeOfLocate right))

def checkedDecode (p : Layout.Actor) : Option Actor :=
  match decode p with
  | none => none
  | some a => if locate a = some p then some a else none

theorem checkedDecodeIff {p : Layout.Actor} {a : Actor} :
    checkedDecode p = some a ↔ locate a = some p := by
  constructor
  · intro hit
    unfold checkedDecode at hit
    cases h : decode p with
    | none => simp [h] at hit
    | some b =>
      rw [h] at hit
      change (if locate b = some p then some b else none) = some a at hit
      by_cases good : locate b = some p
      · rw [ite_eq_left good] at hit
        exact (congrArg locate (Option.some.inj hit)).symm.trans good
      · simp [good] at hit
  · intro found
    simp [checkedDecode, decodeOfLocate found, found]

def ofCell : Cell → Role
  | .instruction (.reserve s w) => .sender s w
  | .instruction (.lane s w _) => .sender s w
  | .instruction (.submit _ s) => .senderCoord s
  | .instruction (.scan d) => .forwardCoord d
  | .instruction (.run d r) | .fullWait d r => .forward d r
  | .instruction (.receive d r) | .returned d r => .reader d r
  | .deliver d s | .applyCredit d s => .link d s

private theorem allParents (c : D) (r : Role) :
    ((phases c r).all fun z => decide (ofCell z = r)) = true := by
  cases r <;> decide +revert +kernel

theorem phaseOwner {c : D} {r : Role} {z : Cell} (atPhase : z ∈ phases c r) :
    ofCell z = r :=
  of_decide_eq_true (List.all_eq_true.mp (allParents c r) z atPhase)

theorem instructionMem (c : D) (w : Worker) :
    Cell.instruction w ∈ phases c (ofCell (.instruction w)) := by
  cases w <;> decide +revert +kernel

theorem currentInstruction {a : Input} {x : World} {k : Site} {w : Worker}
    (c : D) (safe : x.Sound a) (wait : x.waiting a k) (who : k.worker = some w) :
    Cell.instruction w ∈ phases c (ofCell (.instruction w)) ∧
      resolve a x (.instruction w) = k :=
  ⟨instructionMem c w, current safe wait who⟩

def senderDest (c : D) (s : S) (i : D) : D :=
  Fin.ofNat 2 (i.val + c.val + s.val)

theorem senderOrder (c : D) (s : S) :
    phases c (.senderCoord s) =
      [.instruction (.submit (senderDest c s 0) s),
       .instruction (.submit (senderDest c s 1) s)] := by
  decide +revert +kernel

theorem firstCandidate (c : D) (a : Input) (d : D) (r : R) :
    (N9.ForwarderBatch.initial (a.cfg d r)).candidate =
      Fin.ofNat 2 ((2 * c.val) % 2 + 1) := by
  change Fin.ofNat 2 (0 + N9.ForwarderBatch.program.sourceAdvance) =
    Fin.ofNat 2 ((2 * c.val) % 2 + 1)
  have even : (2 * c.val) % 2 = 0 := by omega
  rw [N9.ForwarderBatch.source_poll_stride, even]

theorem pollEvidence {cfg : N9.ForwarderBatch.Inputs}
    {x y : N9.ForwarderBatch.State} {s : S} {sample : Option Nat}
    (edge : N9.ForwarderBatch.Step cfg x (.pollSource s sample) y) :
    x.phase = .poll ∧ s = x.candidate ∧ y.lastPoll = s := by
  cases edge with
  | poll phase _ => exact ⟨phase,rfl,rfl⟩

theorem journalPoll {a : Input} {u : Run a} {d : D} {r : R} {s : S}
    {i : Nat} {sample : Option Nat}
    (logged : u.event d r i = some (.pollSource s sample)) :
    (u.owner d r i).phase = .poll ∧ s = (u.owner d r i).candidate ∧
      (u.owner d r (i+1)).lastPoll = s :=
  pollEvidence (u.emitted logged)

example : decode ⟨0,2,1⟩ = some (1, .forward 0 2) := by decide +kernel
example : decode ⟨2,3,14⟩ = some (1, .reader 0 2) := by decide +kernel
example : decode ⟨0,2,9⟩ = none := by decide +kernel
example : decode ⟨2,3,15⟩ = none := by decide +kernel
example : decode ⟨1,1,0⟩ = none := by decide +kernel

#assert_proof_axioms roundTrip
#assert_proof_axioms decodeOfLocate
#assert_proof_axioms locationUnique
#assert_proof_axioms checkedDecodeIff
#assert_proof_axioms phaseOwner
#assert_proof_axioms instructionMem
#assert_proof_axioms currentInstruction
#assert_proof_axioms senderOrder
#assert_proof_axioms firstCandidate
#assert_proof_axioms pollEvidence
#assert_proof_axioms journalPoll
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Physical
