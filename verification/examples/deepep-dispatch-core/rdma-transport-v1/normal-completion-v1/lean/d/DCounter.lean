import DBarrier
import DProbe

/-! A concrete value-changing adversary. The same original device model
reads 33 at row 19. With one missing host ordering edge the observer may
see 0 at that address while still reading completion code 1. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

variable {n : Nat} {g : Graph} (cut : Cut v n) (z : DeviceView v n input g)

def Bad (d : D) :=
  ∃ x : Direct.Row v d n, x.r = 7 ∧ x.item.key B = (1,9) ∧ x.item.row B d x.r = 19 ∧
    (bytes d).value x (.x 7) = 33 ∧
      ∀ off, DeviceView.Hazard cut z x (.x 7) 0 off

theorem hazard (d : D)
    (zero : ∀ c k, ((z.port d).capture.device c 7).values.initial (.output k (.x 7)) = 0) :
    Bad cut z d := by
  obtain ⟨e,_,col⟩ := witness cut 1 d 1
  let x : Direct.Row v d n := ⟨7,e,col.actual⟩
  have key : e.key B = (1,9) := col.key
  have observed : (bytes d).value x (.x 7) = 33 := by
    change Q.spec ((bytes d).input 7) (e.key B).1 (e.key B).2 (.x 7) = 33
    rw [key]
    rcases two d with rfl|rfl <;> decide +kernel
  refine ⟨x,rfl,key,col.position,observed,?_⟩
  intro off
  exact DeviceView.weakened cut z x (.x 7) 0 zero (fun eq =>
    (show (0 : Nat) ≠ 33 by decide) (eq.trans observed)) off

#assert_proof_axioms hazard
#print axioms hazard
end Q1.Progress.Output.Dispatch.Wrap
