import DProjection
import DAssemble
import DRows

/-! One concrete backend taking B's own two-domain clock. A previously
constructed Joint family may instead be supplied with its original
clock and the convention for RF on nonreads. The preserved execution
is proved by equality before using any result. -/
namespace Q1.Progress.Output.Dispatch.Consumer
open CommVerify.DeepEP.Normal
open Reference (Parts)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}

abbrev Both (v : Pair.Trace B) (n : Nat) (u : DLayout.SharedInput B) :=
  ∀ d, Provided v n (u.bytes d)

variable (z : Both v n u)

abbrev plan (d : D) := DLayout.plan (u.bytes d) (Provided.layout (z d))
abbrev Rings := ∀ d, Provided.Rings (z d)

def Anchored (parts : Parts (plan z)) :=
  ∀ d c, (parts d c).flow.c = (z d).clock c

theorem byClock (d : D) {g : Graph} (y : Capture g (plan z d))
    (clock : ∀ c, (y.network c).clock = (z d).clock c)
    (order : ∀ {r} (j : (plan z d).Event r) b f,
      g.x.cause (y.ingress j b) (y.ev j.1 r (.put j.2 f))) :
    Scheduled v n d y := by
  constructor
  · intro r e t j l m
    have same : Bridge.Matches B d e (z d).plan r j := m
    obtain ⟨hit,last,wait⟩ := Provided.anchor (z d) l same
    have le := Nat.le_of_lt l.path.order.2.1
    have eq : (y.network j.1).clock = (z d).clock j.1 := clock _
    dsimp only
    rw [eq]
    exact ⟨fun b => ⟨Nat.le_of_eq (hit b).symm,Nat.le_trans (Nat.le_of_eq (hit b)) le⟩,
      Nat.le_of_eq last.symm,Nat.le_trans (Nat.le_of_eq last) le,wait⟩
  · exact order

variable {z} {parts : Parts (plan z)}
theorem scheduled (norm : Parts.Normalized parts) (clock : Anchored z parts) (d : D) :
    Scheduled v n d (Parts.capture norm d) := by
  apply byClock z d (Parts.capture norm d) (clock d)
  · intro r j b f
    exact Parts.path norm d j.1 r (Capture.origin _ j).1 (Capture.index _ j) b j.2 f

def attach (ring : Rings z) (norm : Parts.Normalized parts) (clock : Anchored z parts) :
    DeviceView v n u (Parts.graph parts) where
  ch d := (z d).plan.chan
  controls d := Provided.ledger (z d) (ring d)
  port d := ⟨Parts.capture norm d,scheduled norm clock d⟩

theorem preserved (ring : Rings z) (norm : Parts.Normalized parts) (clock : Anchored z parts)
    (d c : D) : ((attach ring norm clock).runs d).run c = parts d c :=
  Parts.original norm d c

#assert_proof_axioms byClock
#assert_proof_axioms scheduled
#assert_proof_axioms preserved
#print axioms preserved
end Q1.Progress.Output.Dispatch.Consumer
