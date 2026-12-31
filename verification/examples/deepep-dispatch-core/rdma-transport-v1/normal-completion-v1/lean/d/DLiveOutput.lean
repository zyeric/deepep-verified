import DShared

/-! The active output submap of the device. No total address mapping
for unused cells is assumed. All competitors on active addresses are
accounted for in the original graph. -/
namespace Q1.Progress.Output.Dispatch.Live
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Stack (output)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (z : DeviceView v n u g) (d : D)

def Unique := ∀ r r' k k' f f', k < (Output.keys B d r).length →
    k' < (Output.keys B d r').length →
    (output z d).addr (.output r k f) = (output z d).addr (.output r' k' f') →
      r = r' ∧ k = k' ∧ f = f'

def Apart (m : Direct.Map v d n g.E g.A) :=
  ∀ r k f s l h, k < (Output.keys B d r).length →
    (output z d).addr (.output r k f) ≠ m.addr (.output s l h)

variable {d} (cut : Cut v n)
include cut

theorem active (x : Direct.Row v d n) (f : F) :
    let slot := output z d
    g.p.access (slot.writer x (.output f)) = .write ∧
    (¬ g.p.initializes (slot.writer x (.output f))) ∧
    g.p.address (slot.writer x (.output f)) = slot.addr (Direct.cell x (.output f)) ∧
    (∀ w, g.p.access w = .write → g.p.address w = slot.addr (Direct.cell x (.output f)) →
       w = slot.writer x (.output f) ∨ g.p.initializes w) ∧
    g.p.writeValue (slot.writer x (.output f)) = (u.bytes d).value x f := by
  have walk := DLayout.aligned (u.bytes d) (z.controls d).layout cut.cold
    cut.done.complete (z.controls d).votes
  have fields := Host.fields (z.port d).capture walk x f
  refine ⟨?_,?_,?_,?_,fields.2.2⟩
  all_goals
    obtain ⟨j,_,eq⟩ := Capture.locate walk x
    obtain ⟨atAddr,atWriter,_⟩ := (z.port d).capture.locations (x := x) eq f
    unfold output
    rw [atWriter]
  · exact ((z.port d).capture.emit j f).1
  · exact ((z.port d).capture.emit j f).2.2
  · rw [atAddr]; exact ((z.port d).capture.emit j f).2.1
  · rw [atAddr]; exact (z.port d).capture.possible j f

theorem cover {r : R} {k : Nat} {f : F} {w : g.E} (lt : k < (Output.keys B d r).length)
    (wr : g.p.access w = .write) (loc : g.p.address w = (output z d).addr (.output r k f)) :
    g.p.initializes w ∨ ∃ y a, w = (output z d).writer y (.output a) := by
  obtain ⟨e,actual,pos,_⟩ := ((cut.rows d r).rows k).mp lt
  subst k
  rcases (active z cut ⟨r,e,actual⟩ f).2.2.2.1 w wr loc with chosen|init
  · exact .inr ⟨⟨r,e,actual⟩,f,chosen⟩
  · exact .inl init

#assert_proof_axioms active
#assert_proof_axioms cover
#print axioms active
end Q1.Progress.Output.Dispatch.Live
