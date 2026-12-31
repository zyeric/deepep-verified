import DNegativeFresh

/-! Optional experiment. Check one endpoint of each trace separately
against a small explicit endpoint. No full World is reduced here. -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open Tapes (twin)
set_option maxRecDepth 16000
set_option maxHeartbeats 180000

def launch : Launch := { twin with nvlLag := 1 }
def early := Native.extend launch (Tapes.tape 0 1)
def late := Native.extend launch delayed

private def target : Endpoint where
  owner := {
    phase := .outer
    remaining := fun _ => 0
    rdmaHead := fun _ => 1
    rdmaTail := fun _ => 1
    lastPoll := 1
    nvlHead := 0
    nvlTail := 2
    nvlPublished := 2
    lastBatchStore := fun _ => some 1
    retiredBit := false }
  window := ⟨2,2,2,1,2⟩
  posted := 2
  copying := none

/- Compare every field, with function extensionality as in VNecHistory. -/
private def EndAgreement (x y : Endpoint) :=
  (∀ s, x.owner.remaining s = y.owner.remaining s ∧
    x.owner.rdmaHead s = y.owner.rdmaHead s ∧ x.owner.rdmaTail s = y.owner.rdmaTail s ∧
    x.owner.lastBatchStore s = y.owner.lastBatchStore s) ∧
  x.owner.phase = y.owner.phase ∧ x.owner.lastPoll = y.owner.lastPoll ∧
  x.owner.nvlHead = y.owner.nvlHead ∧ x.owner.nvlTail = y.owner.nvlTail ∧
  x.owner.nvlPublished = y.owner.nvlPublished ∧ x.owner.retiredBit = y.owner.retiredBit ∧
  x.posted = y.posted ∧ x.copying = y.copying ∧ x.window = y.window

private instance (x y) : Decidable (EndAgreement x y) := by
  unfold EndAgreement
  infer_instance

private theorem endpointFields {x y : Endpoint} (eq : EndAgreement x y) : x = y := by
  obtain ⟨columns,phase,poll,head,tail,published,ret,input,copy,win⟩ := eq
  have rem := funext fun s => (columns s).1
  have rd := funext fun s => (columns s).2.1
  have wr := funext fun s => (columns s).2.2.1
  have last := funext fun s => (columns s).2.2.2
  clear columns
  rcases x with ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,_,_,_⟩
  rcases y with ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,_,_,_⟩
  simp_all

private theorem leftMeasurement : EndAgreement ((early.state 32 0).endp 0 0) target := by
  decide +kernel

private theorem rightMeasurement : EndAgreement ((late.state 32 0).endp 0 0) target := by
  decide +kernel

theorem affectedEndpoint : (early.state 32 0).endp 0 0 = (late.state 32 0).endp 0 0 :=
  (endpointFields leftMeasurement).trans (endpointFields rightMeasurement).symm

#assert_proof_axioms affectedEndpoint
#print axioms affectedEndpoint
end Q1.Progress.Output.DispatchNegative.Lag
