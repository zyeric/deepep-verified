import W2PlusTier
import W2PlusEvery

/-! Resolve the bracket question at the level of relations and exact
restrictions: on the sparse product these *new* edges fit the very
same masks. No tier order is included in the resulting execution. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO W2PO.Sparse
open _root_.W2.Mask (Family)
set_option maxRecDepth 49152
set_option maxHeartbeats 4700000

section Policy
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} (q : Supplied u fit h done)
local notation "b0" => channels u h done fit

def Rails (rel : q.source.g.E → q.source.g.E → Prop) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ j : (Consumer.plan b0 d).Event x.r,
    DLayout.RowLink v n d x.r (Consumer.plan b0 d) x.item j →
    ∀ byte f k,
      rel ((q.placed.received d).ingress j byte) (q.source.write d x f) ∧
      rel (q.source.read d x f) ((q.placed.received d).ev j.1 x.r (.put j.2 k))

theorem alreadyClosed {s} (good : Family q.source.g.p q.source.g.x (Combined q) s) (m : Nat) :
    Rails q (fun i j => s m j → s m i) := by
  intro d x j pos byte f k
  obtain ⟨t,line0⟩ := line h.cold x.actual
  have same : Bridge.Matches B d x.item (b0 d).plan x.r j := pos.matched
  have eq := (Provided.anchor (b0 d) line0 same).1 byte
  have mark := W2PO.Sparse.Window.allHits q d j.1 x.r j.2 byte
  rw [q.placed.anchored] at mark
  have mark' := (congrArg (fun t0 => W2PO.Sparse.Window.Labels q.placed
    ((q.placed.received d).ingress j byte) t0) eq).mp mark
  have hit := good.exactAt _ _ (.inl mark') m
  have fill := good.exactAt (q.source.write d x f) t.copy
    (.inr ⟨d,x,t,line0,.fill f,rfl,rfl⟩) m
  have pull := good.exactAt (q.source.read d x f) t.copy
    (.inr ⟨d,x,t,line0,.pull f,rfl,rfl⟩) m
  exact ⟨fun live => hit.mpr (fill.mp live),fun live =>
    pull.mpr (hit.mp (good.past m _ _ (q.placed.visible d j byte k) live))⟩
end Policy

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n) (a : Source v n u)
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => atCut h.cold done
local notation "base0" => front b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "q0" => product fit h done a
local notation "p0" => framed fit h done a

theorem exactEdges (R : (q0).source.g.E → (q0).source.g.E → Prop) :
    (∀ i j, (p0).edge i j → R i j) ↔ Rails q0 R :=
  Frame.pair_iff (InPlace.view base0 size0) a R

theorem lifting {seen} (good : Family (q0).source.g.p (q0).source.g.x (Combined q0) seen) :
    Family (q0).source.g.p (p0).x (Combined q0) seen ∧
    Family (p0).stamp.program (p0).x (Combined q0) seen := by
  have test := fun m => (exactEdges fit h done a _).mpr (alreadyClosed q0 good m)
  exact ⟨((p0).family_old_program _ _).mpr ⟨good,test⟩,((p0).family_iff _ _).mpr ⟨good,test⟩⟩

theorem bracketed (ok : AllCuts q0) :
    let q := q0
    let r := p0
    Consistent q.source.g.p r.x ∧ Consistent r.stamp.program r.x ∧
    Rails q r.x.cause ∧ Rails q r.stamp.program.programOrder ∧
    r.x.readsFrom = q.source.g.x.readsFrom ∧ r.x.readValue = q.source.g.x.readValue ∧
    r.x.coherence = q.source.g.x.coherence ∧
    (∀ i j, q.source.g.p.address i = q.source.g.p.address j →
      (r.x.cause i j ↔ q.source.g.x.cause i j)) ∧
    Family q.source.g.p r.x (Combined q) (prefixAt q) ∧
    Family r.stamp.program r.x (Combined q) (prefixAt q) := by
  intro q r
  exact ⟨r.valid,r.stamp.consistent,(exactEdges fit h done a _).mp (fun _ _ e => Hull.add e),
    (exactEdges fit h done a _).mp (fun _ _ e => Or.inr e),
    rfl,rfl,rfl,fun _ _ eq => r.sameLocation eq,lifting fit h done a ok.family⟩

#assert_proof_axioms alreadyClosed
#assert_proof_axioms exactEdges
#assert_proof_axioms lifting
#assert_proof_axioms bracketed
#print axioms bracketed
end Q1.Progress.Output.Dispatch.W2.Full
