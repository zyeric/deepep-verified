import W2POEdges

/-! Exact separation of two questions. On fixed P,X the target needs
Links. If adding PO to P is permitted but X must stay fixed, cause is
necessary and sufficient. The forward argument uses no old provider. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g}
    {m : ∀ d, Direct.Map v d n g.E g.A}
    {w : ∀ d, EveningC.Gear v d n g.E g.A}
    (o : Observers z)

def Shared (m : ∀ d, Direct.Map v d n g.E g.A)
    (w : ∀ d, EveningC.Gear v d n g.E g.A) (P : Program g.E g.A Nat) :=
  ∀ d, EveningC.Provider v n (u.bytes d) P g.x (Live.all o m d) (w d)

theorem necessary {P : Program g.E g.A Nat} (h : Shared o m w P) :
    Need z m (Direct.Link P g.x) := by
  intro d x t f used
  cases t with
  | rdma _ => exact False.elim used
  | output _ => exact False.elim used
  | tile b =>
    change f = .x b at used
    subst f
    exact (h d).links.hidden x b
  | slot t => exact (h d).links.scalar x f t used

theorem shared_before {P : Program g.E g.A Nat} (h : Shared o m w P) :
    Overlay.Before z m :=
  links_force_before z m (h 0).flight.ok (necessary o h)

def idle (g : Graph) : Schedule g where
  extra _ _ := False
  justified h := False.elim h

theorem idle_program : (idle g).program = g.p := by
  simp [Schedule.program,idle]

variable (old : ∀ d, EveningC.Provider v n (u.bytes d) g.p g.x (m d) (w d))
    (cells : ∀ d, Direct.Binding v n (u.bytes d) g.p g.x (Live.all o m d))

include old cells in
theorem scheduled_iff (s : Schedule g) :
    Shared o m w s.program ↔ Need z m (Direct.Link s.program g.x) := by
  refine ⟨necessary o,?_⟩
  intro h d
  exact Overlay.provider (d := d) (m := m d) o s
    (fun x b => h d x (.tile b) (.x b) rfl)
    (fun x f t slot => h d x (.slot t) f slot) (old d) (cells d)

include old cells in
theorem unchanged_iff :
    Shared o m w g.p ↔ Need z m (Direct.Link g.p g.x) := by
  have h := scheduled_iff o old cells (idle g)
  rw [idle_program] at h
  exact h

include old cells in
theorem extend_iff :
    (∃ s : Schedule g, Shared o m w s.program) ↔ Overlay.Before z m := by
  constructor
  · rintro ⟨s,h⟩
    exact shared_before o h
  · intro pre
    obtain ⟨s,links⟩ := (some_schedule_iff z m).mpr pre
    exact ⟨s,(scheduled_iff o old cells s).mpr links⟩

/- In D's completed application the background binding is constructed
from original observations and address separation. No target provider,
target Link or target RF is required to construct this premise. -/
include old in
theorem complete (cut : Cut v n) (sep : ∀ d, Live.Unique z d)
    (apart : ∀ d, Live.Apart z d (m d)) :
    (Shared o m w g.p ↔ Need z m (Direct.Link g.p g.x)) ∧
    ((∃ s : Schedule g, Shared o m w s.program) ↔ Overlay.Before z m) := by
  have bound := fun d => Live.binding o (old d).binding cut (sep d) (apart d)
  exact ⟨unchanged_iff o old bound,extend_iff o old bound⟩

#assert_proof_axioms necessary
#assert_proof_axioms shared_before
#assert_proof_axioms idle_program
#assert_proof_axioms scheduled_iff
#assert_proof_axioms unchanged_iff
#assert_proof_axioms extend_iff
#assert_proof_axioms complete
#print axioms unchanged_iff
#print axioms extend_iff
#print axioms complete
end Q1.Progress.Output.Dispatch.W2PO
