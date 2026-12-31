import W2RiseAttach
import W2RiseCells

/-! Reuse one supplied model. Move its source, reattach its byte and
queue projections separately, and reuse its existing host identities. -/
namespace Q1.Progress.Output.Dispatch.W2.Rise
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO
set_option maxRecDepth 49152
set_option maxHeartbeats 3800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} (q : Supplied u fit h done) {p : Order q.source.g}
    (r : Trim p) (fl : ∀ d, Separate p (q.placed.received d))
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit

def source : Source v n u :=
  ⟨r.graph,q.source.m,q.source.w,fun d => forward r r.valid (q.source.provider d)⟩

include fl in
noncomputable def place : InPlace b0 r.graph where
  received d := capture r (q.placed.received d) (fl d)
  anchored := q.placed.anchored
  visible d _ j b f := .keep (q.placed.visible d j b f)

theorem programs (d : D) : (place q r fl).run d = q.placed.run d := by
  apply Reattach.ext
  intro c
  have left := ((place q r fl).exactRun size0 d c).1
  have right := (q.placed.exactRun size0 d c).1
  have middle := joint r (q.placed.received d) (fl d) c
  exact eq_of_heq (left.trans ((heq_of_eq middle).trans right.symm))

noncomputable def hosts : Observers ((place q r fl).view size0) where
  host := q.observers.host
  ordered d := ⟨(q.observers.ordered d).cell,
    fun x f => forwardLink r ((q.observers.ordered d).sync x f)⟩
  distinct := q.observers.distinct

include fl in
noncomputable def lifted : Supplied u fit h done :=
  ⟨source q r,place q r fl,hosts q r fl,q.shares⟩

theorem retained :
    let z := lifted q r fl
    z.source.g.p = q.source.g.p ∧ z.source.g.x = r.x ∧
    z.source.m = q.source.m ∧ z.source.w = q.source.w ∧
    z.observers.host = q.observers.host ∧ (∀ d, z.placed.run d = q.placed.run d) ∧
    z.Checked ∧ q.Agree z :=
  ⟨rfl,rfl,rfl,rfl,rfl,programs q r fl,(lifted q r fl).checked,q.agree _⟩

theorem repaired (rail : Full.Rails q r.x.cause) :
    let z := lifted q r fl
    Ordered.Bracket (z.placed.view size0) z.source.write z.source.read ∧
    Ordered.XFlow (z.placed.view size0) z.observers z.source.m z.source.write z.source.read := by
  intro z
  have around : Ordered.Bracket (z.placed.view size0) z.source.write z.source.read :=
    fun d x j _ ev byte f k => rail d x j ev.positions byte f k
  have localOrder : Ordered.Private z.source.g z.source.write z.source.read :=
    fun d x w => ((z.source.provider d).flight.supply x (.x w)).cause z.source.g.ok
  exact ⟨around,Ordered.path z.checked.1.through around localOrder⟩

#assert_proof_axioms source
#assert_proof_axioms place
#assert_proof_axioms programs
#assert_proof_axioms hosts
#assert_proof_axioms lifted
#assert_proof_axioms retained
#assert_proof_axioms repaired
#print axioms repaired
end Q1.Progress.Output.Dispatch.W2.Rise
