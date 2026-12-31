import W2POProvider

/-! A second model-only schedule. Route a Link through the original
C writer. No read-to-emit PO pair is added. This is an alternative for
a graph containing that old writer, not a hardware interpretation. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g}
    {m : ∀ d, Direct.Map v d n g.E g.A}
    {w : ∀ d, EveningC.Gear v d n g.E g.A}

def Relayable (z : DeviceView v n u g) (m : ∀ d, Direct.Map v d n g.E g.A) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ f,
    g.x.cause ((m d).writer x (.output f)) ((Stack.output z d).writer x (.output f))

def relay (via : Relayable z m) : Schedule g where
  extra i j := ∃ d, ∃ x : Direct.Row v d n, ∃ f,
    i = (m d).writer x (.output f) ∧ j = (Stack.output z d).writer x (.output f)
  justified := by
    rintro _ _ ⟨d,x,f,rfl,rfl⟩
    exact via d x f

variable (old : ∀ d, EveningC.Provider v n (u.bytes d) g.p g.x (m d) (w d))
    (via : Relayable z m)

include old in
theorem routed : Need z m (Direct.Link (relay via).program g.x) := by
  intro d x t f used
  have source : Direct.Link g.p g.x ((m d).read x t) ((m d).writer x (.output f)) := by
    cases t with
    | rdma _ => exact False.elim used
    | output _ => exact False.elim used
    | tile b =>
      change f = .x b at used
      subst f
      exact (old d).links.hidden x b
    | slot t => exact (old d).links.scalar x f t used
  exact .trans ((relay via).link source) (.localOrder (.inr ⟨d,x,f,rfl,rfl⟩))

/- No added PO begins at a typed read, even for operands outside Uses.
Aliases cannot make a read coincide with one of the sponsoring writes. -/
include old in
theorem read_unchanged {i j : g.E} (rd : g.p.access i = .read) :
    (relay via).program.programOrder i j ↔ g.p.programOrder i j := by
  refine ⟨?_,Or.inl⟩
  rintro (po|⟨d,x,f,atWriter,_⟩)
  · exact po
  · have wr := (old d).memory.emit x f
    rw [atWriter,wr] at rd
    cases rd

include old in
theorem direct_unchanged : Need z m (fun i j =>
    (relay via).program.programOrder i j ↔ g.p.programOrder i j) := by
  intro d x t f used
  apply read_unchanged old via
  cases t with
  | rdma _ => exact False.elim used
  | output _ => exact False.elim used
  | tile b => exact ((old d).memory.tile b).reader x
  | slot t => exact ((old d).memory.slot t).reader x

include old in
theorem routed_provider (o : Observers z)
    (cells : ∀ d, Direct.Binding v n (u.bytes d) g.p g.x (Live.all o m d)) :
    Shared o m w (relay via).program :=
  (scheduled_iff o old cells (relay via)).mpr (routed old via)

#assert_proof_axioms relay
#assert_proof_axioms routed
#assert_proof_axioms read_unchanged
#assert_proof_axioms direct_unchanged
#assert_proof_axioms routed_provider
#print axioms direct_unchanged
#print axioms routed_provider
end Q1.Progress.Output.Dispatch.W2PO
