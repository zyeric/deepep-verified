import W2RiseKeep
import W2PlusExample
import W2PlusHosts

/-! Instantiate the separate-projection test on the actual sparse
product. The original six program-order families remain in place. We
extend only cause in this customer. -/
namespace Q1.Progress.Output.Dispatch.W2.Rise
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO W2PO.Sparse Full
set_option maxRecDepth 49152
set_option maxHeartbeats 6800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n) (a : Source v n u)
local notation "q0" => product fit h done a
local notation "p0" => framed fit h done a

theorem separated : ∀ d, Separate (Full.rank fit h done a) ((q0).placed.received d) := by
  intro d
  constructor
  · intro c s i j
    rfl
  intro c r i j
  rfl

noncomputable def connect : Supplied u fit h done :=
  lifted q0 p0 (separated fit h done a)

theorem connected :
    let z := connect fit h done a
    z.source.g.p = (q0).source.g.p ∧ z.source.g.x = (p0).x ∧
    z.source.m = (q0).source.m ∧ z.source.w = (q0).source.w ∧
    z.observers.host = (q0).observers.host ∧ (∀ d, z.placed.run d = (q0).placed.run d) ∧
    z.Checked ∧ (q0).Agree z ∧
    Ordered.Bracket (z.placed.view (rings u h done fit)) z.source.write z.source.read ∧
    Ordered.XFlow (z.placed.view (rings u h done fit))
      z.observers z.source.m z.source.write z.source.read := by
  have flat := separated fit h done a
  obtain ⟨pr,ex,mp,gr,host,runs,ck,ag⟩ := retained q0 p0 flat
  have needed := (exactEdges fit h done a (p0).x.cause).mp (fun _ _ edge => Hull.add edge)
  exact ⟨pr,ex,mp,gr,host,runs,ck,ag,repaired q0 p0 flat needed⟩

theorem timing (ok : AllCuts q0) :
    let z := connect fit h done a
    Full.Complete z ∧ AllCuts z ∧ prefixAt z = prefixAt q0 ∧
    ∀ k, ((∀ i, prefixAt z k i) ↔ v.Finished k) ∧
      (∀ d r j f, prefixAt z k (z.observers.host d r j f) ↔ v.Finished k) := by
  intro z
  have old := (Full.lifting fit h done a ok.family).1
  obtain ⟨full,cal,id⟩ := sameLimits q0 p0 (separated fit h done a) ok old
  refine ⟨full,cal,id,?_⟩
  change ∀ k, ((∀ i, prefixAt (connect fit h done a) k i) ↔ v.Finished k) ∧
    (∀ d r j f, prefixAt (connect fit h done a) k ((q0).observers.host d r j f) ↔ v.Finished k)
  have same : prefixAt (connect fit h done a) = prefixAt q0 := id
  rw [same]
  exact hostGate fit h done a

#assert_proof_axioms separated
#assert_proof_axioms connect
#assert_proof_axioms connected
#assert_proof_axioms timing
#print axioms connected
#print axioms timing
end Q1.Progress.Output.Dispatch.W2.Rise
