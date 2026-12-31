import CommVerify.ProxySnapshot
import HopperRelease

namespace N9.ReceiverProxy
open CommVerify.EventGraph CommVerify.ProxySnapshot

/-! Two one-byte projections with the same publication, acquire and
issue order. In both cases *all* writes are already delivered at the
flag. Causality and coherence are identical. The effective observation
point and corresponding source and value differ. The stale projection
is not a PTX execution or a claim about the existence of a Hopper cache.
Asynchronous capture has no implicit generic program-order edge here. -/
abbrev E := Fin 6
abbrev prior : E := 0
abbrev currentWrite : E := 1
abbrev tail : E := 2
abbrev acquire : E := 3
abbrev issue : E := 4
abbrev capture : E := 5

def pr : Program E Nat Nat where
  access e := if e ≤ tail then .write else if e = issue then .other else .read
  address e := if e = tail ∨ e = acquire then 18592 else 0
  writeValue e := if e = currentWrite then 4 else if e = tail then 6 else 0
  programOrder a b := (a = currentWrite ∧ b = tail) ∨ (a = acquire ∧ b = issue)
  release e := e = tail
  acquire e := e = acquire
  scopeCompatible a b := a = tail ∧ b = acquire
  initializes e := e = prior

def ex (old : Bool) : Execution E Nat where
  readsFrom e := if e = acquire then tail else if old then prior else currentWrite
  readValue e := if e = acquire then 6 else if old then 0 else 4
  coherence a b := a = prior ∧ b = currentWrite
  cause a b := a < b ∧ (b ≤ issue ∨ a = prior)

theorem sameOrder : (ex true).cause = (ex false).cause ∧
    (ex true).coherence = (ex false).coherence := ⟨rfl,rfl⟩

def packet : HopperRelease.Publication :=
  ⟨1,2,3,5,7,10,0,fun _ => ⟨2,4,true,0⟩⟩

def arrival (w : E) := if w = currentWrite then (packet.bytes 0).delivered else 0

def snapshot (old : Bool) : Lookup :=
  ⟨packet.acquired,8,10,if old then 3 else 9,old⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192

theorem consistent (old : Bool) : Consistent pr (ex old) := by
  have noRF : ∀ r, pr.access r = .read →
      ¬ (ex old).cause r ((ex old).readsFrom r) := by
    cases old <;> dsimp only [pr,ex] <;> decide +kernel
  have noFR : ∀ r w, pr.access r = .read →
      (ex old).coherence ((ex old).readsFrom r) w → ¬ (ex old).cause w r := by
    cases old <;> dsimp only [pr,ex] <;> decide +kernel
  constructor
  case noCommunicationCycle =>
    intro a b caus comm
    cases comm with
    | readsFrom read => exact noRF _ read caus
    | fromRead read co => exact noFR _ _ read co caus
  all_goals cases old <;> dsimp only [pr,ex] <;> decide +kernel

theorem supplied :
    packet.basic ∧ packet.fenceLaw ∧ packet.participates ∧ packet.ready := by
  simp [packet,HopperRelease.Publication.basic,HopperRelease.Publication.fenceLaw,
        HopperRelease.Publication.participates,HopperRelease.Publication.ready]

theorem alternatives (old : Bool) :
    (snapshot old).wellFormed ∧ SerialAt (ex old) arrival capture (snapshot old) ∧
    (ex old).readsFrom acquire = tail ∧ (ex old).readValue acquire = 6 ∧
    (ex old).cause currentWrite issue ∧
    (ex old).readValue capture = (if old then 0 else 4) := by
  cases old <;> dsimp only [ex,SerialAt, Lookup.wellFormed] <;> decide +kernel

theorem noOldImport : ¬ (snapshot true).imported := by
  rintro ⟨f,h,_,v⟩
  exact Nat.not_le_of_gt (show (snapshot true).validated < (snapshot true).observed by decide)
    (Nat.le_trans h (v rfl))

theorem directFresh :
    ¬ (ex false).coherence ((ex false).readsFrom capture) currentWrite := by
  have ⟨ok,serial,_⟩ := alternatives false
  apply excludeOlder serial
  exact Nat.le_trans (supplied.2.2.2 0) (Nat.le_trans (show packet.flagVisible ≤
    (snapshot false).observed by decide) (Lookup.sufficient ok (.inl rfl)))

#assert_proof_axioms sameOrder
#assert_proof_axioms consistent
#assert_proof_axioms supplied
#assert_proof_axioms alternatives
#assert_proof_axioms noOldImport
#assert_proof_axioms directFresh
end N9.ReceiverProxy
