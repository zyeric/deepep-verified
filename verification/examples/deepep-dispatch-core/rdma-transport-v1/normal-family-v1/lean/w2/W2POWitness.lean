import W2POBoundary

/-! Same original B and C, same appearances, reads, values and coherence.
Test the output obligations before adding cross-component program order. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g}
    {m : ∀ d, Direct.Map v d n g.E g.A}
    {w : ∀ d, EveningC.Gear v d n g.E g.A}
    (o : Observers z)

structure Base (o : Observers z) (m : ∀ d, Direct.Map v d n g.E g.A)
    (w : ∀ d, EveningC.Gear v d n g.E g.A) : Prop where
  prior : ∀ d, EveningC.Provider v n (u.bytes d) g.p g.x (m d) (w d)
  bound : ∀ d, Direct.Binding v n (u.bytes d) g.p g.x (Live.all o m d)
  uniq : ∀ d, Live.Unique z d
  apart : ∀ d, Live.Apart z d (m d)

structure Positive (o : Observers z) (m : ∀ d, Direct.Map v d n g.E g.A)
    (w : ∀ d, EveningC.Gear v d n g.E g.A) : Prop where
  base : Base o m w
  before : Overlay.Before z m
  absent : Need z m (fun i j => ¬ Direct.Link g.p g.x i j)
  direct : Shared o m w (proposed z m)
  indirect : ∃ s : Schedule g, Shared o m w s.program ∧
    Need z m (fun i j => ¬ s.program.programOrder i j ∧ Direct.Link s.program g.x i j)

structure Negative (o : Observers z) (m : ∀ d, Direct.Map v d n g.E g.A)
    (w : ∀ d, EveningC.Gear v d n g.E g.A) : Prop where
  base : Base o m w
  reverse : Need z m (fun i j => g.x.cause j i ∧ ¬ g.x.cause i j)
  missing : ¬ Overlay.Before z m
  invalid : ¬ Consistent (proposed z m) g.x
  impossible : ∀ (P : Program g.E g.A Nat) (gear : ∀ d, EveningC.Gear v d n g.E g.A),
    ¬ Shared o m gear P

/-- One missing causal pair blocks *every* program with the same X and
target map. This does not assert that erasing just that pair preserves
transitivity. -/
theorem one_missing {d} (x : Direct.Row v d n) (t : Direct.Stage) (f : F)
    (used : Overlay.Uses t f)
    (missing : ¬ g.x.cause ((m d).read x t) ((Stack.output z d).writer x (.output f))) :
    (¬ Overlay.Before z m) ∧ (¬ Consistent (proposed z m) g.x) ∧
      ∀ (P : Program g.E g.A Nat) (gear : ∀ d, EveningC.Gear v d n g.E g.A),
        ¬ Shared o m gear P := by
  have no : ¬ Overlay.Before z m := fun h => missing (h d x t f used)
  exact ⟨no,fun ok => no ((valid_iff z m).mp ok),fun _ _ h => no (shared_before o h)⟩

theorem one_unlinked {d} (x : Direct.Row v d n) (t : Direct.Stage) (f : F)
    (used : Overlay.Uses t f)
    (missing : ¬ Direct.Link g.p g.x ((m d).read x t) ((Stack.output z d).writer x (.output f))) :
    ∀ gear, ¬ Shared o m gear g.p :=
  fun _ h => missing (necessary o h d x t f used)

theorem positive (base : Base o m w) (before : Overlay.Before z m)
    (absent : Need z m (fun i j => ¬ Direct.Link g.p g.x i j))
    (via : Relayable z m) : Positive o m w := by
  refine ⟨base,before,absent,?_,relay via,routed_provider base.prior via o base.bound,?_⟩
  · exact (scheduled_iff o base.prior base.bound (Overlay.schedule before)).mpr
      (fun _ x t f used => Overlay.localEdge before x t f used)
  · intro d x t f used
    have absentPO : ¬ g.p.programOrder ((m d).read x t)
        ((Stack.output z d).writer x (.output f)) :=
      fun po => absent d x t f used (.localOrder po)
    exact ⟨fun po => absentPO ((direct_unchanged base.prior via d x t f used).mp po),
      routed base.prior via d x t f used⟩

variable (p : Boundary g) (a : Entrance.Source v n u)

abbrev carried (g : Graph) (a : Entrance.Source v n u) (d : D) :=
  Boundary.gear a.g (a.w d) g

theorem prior (cut : Cut v n) (sep : ∀ d, Live.Unique z d) :
    Base (p.observing a.g o) (Collate.maps g a.g a.m) (carried g a) := by
  have old := fun d => p.provider a.g (a.provider d)
  have uniq := fun d => p.unique a.g (sep d)
  have apart := fun d => p.apart a.g z (a.m d)
  exact ⟨old,fun d => Live.binding (p.observing a.g o) (old d).binding cut (uniq d) (apart d),
    uniq,apart⟩

theorem inserted (cut : Cut v n) (sep : ∀ d, Live.Unique z d)
    (pre : Overlay.Before (p.inserted a.g z) (Collate.maps g a.g a.m)) :
    Positive (p.observing a.g o) (Collate.maps g a.g a.m) (carried g a) := by
  have late := (before_iff_late p z a.g a.m).mp pre
  exact positive (p.observing a.g o) (prior o p a cut sep) pre
    (woven_unlinked p z a.g a.m) ((via_iff_late p z a.g a.m).mpr late)

theorem counter (cut : Cut v n) (sep : ∀ d, Live.Unique z d)
    {d} (x : Direct.Row v d n) :
    Negative ((reverseGap g).observing a.g o) (Collate.maps g a.g a.m) (carried g a) := by
  have rev := reversed z a.g a.m
  obtain ⟨fail,bad,impossible⟩ :=
    one_missing (g := (reverseGap g).woven a.g) (z := (reverseGap g).inserted a.g z)
      ((reverseGap g).observing a.g o) (m := Collate.maps g a.g a.m)
      x (.slot (.domain 0)) .domain rfl (rev d x (.slot (.domain 0)) .domain rfl).2
  exact ⟨prior o (reverseGap g) a cut sep,rev,fail,bad,impossible⟩

def Preserves (o : Observers z) (p q : Boundary g) (a : Graph) :=
  (p.woven a).p = (q.woven a).p ∧
  (p.woven a).x.readsFrom = (q.woven a).x.readsFrom ∧
  (p.woven a).x.readValue = (q.woven a).x.readValue ∧
  (p.woven a).x.coherence = (q.woven a).x.coherence ∧
  (∀ i, ∀ x y : (Collate.pair g a i).E,
    (p.woven a).x.cause ⟨i,x⟩ ⟨i,y⟩ ↔ (q.woven a).x.cause ⟨i,x⟩ ⟨i,y⟩) ∧
  ∀ d, Stack.output (p.inserted a z) d = Stack.output (q.inserted a z) d ∧
    (p.observing a o).host d = (q.observing a o).host d ∧
    ((p.inserted a z).runs d) = ((q.inserted a z).runs d)

theorem preserves (q : Boundary g) (other : Graph) : Preserves o p q other :=
  ⟨rfl,rfl,rfl,rfl,
    fun _ _ _ => (p.internal other).trans (q.internal other).symm,
    fun d => ⟨(p.output other z d).trans (q.output other z d).symm,rfl,
      (p.original other z d).trans (q.original other z d).symm⟩⟩

#assert_proof_axioms one_missing
#assert_proof_axioms one_unlinked
#assert_proof_axioms positive
#assert_proof_axioms prior
#assert_proof_axioms inserted
#assert_proof_axioms counter
#assert_proof_axioms preserves
#print axioms positive
#print axioms counter
#print axioms preserves
end Q1.Progress.Output.Dispatch.W2PO
