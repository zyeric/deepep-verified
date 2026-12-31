import AMSelected

/-! For arbitrary selected edges between basis and links, test the
selected order itself. Requiring the post edges recovers exactly the
old ByRead criterion. No such lower bound is assumed from basis alone. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.DeepEP.Normal (F)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Issue Posting Event active pull deposit)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    (S : Event p → Event p → Prop) (C : (Issue v → Nat) → Prop)
    {R : Event p → Event p → Prop}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p

def ForwardFor :=
  ∀ a, C a → ∀ i j, S i j → stamp (trial a) i ≤ stamp (trial a) j

theorem envelopeForward (fwd : ForwardFor u cold p S C) (agree : Compatible u cold p C) :
    ForwardFor u cold p (envelopeFor u cold p S C) C := by
  rintro a ma i j (step|⟨b,mb,left,right,lt⟩)
  · exact fwd a ma i j step
  exact agree b mb a ma i j left right lt

/-- A path whose endpoints tie on every clock has no strict
cross-clock edge. This also applies to a possible cycle. -/
theorem tiedPath (fwd : ForwardFor u cold p S C) (agree : Compatible u cold p C)
    {i j : Event p} (path : Chain (envelopeFor u cold p S C) i j) :
    (∀ a, C a → stamp (trial a) i = stamp (trial a) j) → Chain S i j := by
  have orderedAll := envelopeForward u cold p S C fwd agree
  induction path with
  | edge step =>
    intro tied
    rcases step with old|⟨a,ma,_,_,lt⟩
    · exact .edge old
    exact (Nat.ne_of_lt lt (tied a ma)).elim
  | join left right first last =>
    intro tied
    refine .join (first ?_) (last ?_)
    · intro a ma
      have lo := left.coarse (s := trial a) (orderedAll a ma)
      have hi := right.coarse (s := trial a) (orderedAll a ma)
      exact Nat.le_antisymm lo (Nat.le_trans hi (Nat.le_of_eq (tied a ma).symm))
    intro a ma
    have lo := left.coarse (s := trial a) (orderedAll a ma)
    have hi := right.coarse (s := trial a) (orderedAll a ma)
    exact Nat.le_antisymm hi (Nat.le_trans (Nat.le_of_eq (tied a ma).symm) lo)

theorem selectedWorks (keep : ∀ i j, basis (program base) i j → S i j)
    (sub : ∀ i j, S i j → links u cold p i j)
    (fwd : ForwardFor u cold p S C) (agree : Compatible u cold p C) :
    WorksFor u cold p S C (envelopeFor u cold p S C) := by
  apply (worksFor_iff u cold p S C keep).mpr
  refine ⟨?_,fun _ _ h => .edge h⟩
  intro i loop
  have short := tiedPath u cold p S C fwd agree loop (fun _ _ => rfl)
  exact EveningC.SerialCut.irrefl _ ((short.enlarge sub).clock (linksSub u cold p))

theorem selectedNeeds (keep : ∀ i j, basis (program base) i j → S i j)
    (sub : ∀ i j, S i j → links u cold p i j)
    (ok : WorksFor u cold p S C R) :
    ForwardFor u cold p S C ∧ Compatible u cold p C := by
  have paths0 := ((worksFor_iff u cold p S C keep).mp ok).2
  have cov := generatedFor u cold p S keep ok.1
  obtain ⟨g,⟨X,valid⟩,all⟩ := ok
  have nb (a) (ma : C a) :=
    (calendarCovered u cold p a cov valid).mp (all X valid a ma)
  constructor
  · intro a ma i j h
    have link := sub i j h
    have left : active base i := by
      rcases link with loc|dep
      · exact left_active loc.1
      exact (depActive u cold p dep).1
    have right := Deps.flowLive u cold p (Deps.linksFlow u cold p i j link)
    exact nb a ma i j left right ((g i j h).causal valid)
  intro a ma b mb i j left right lt
  exact nb b mb i j left right ((paths0 i j (.inr ⟨a,ma,left,right,lt⟩)).causal valid)

theorem selectedOrder_iff (keep : ∀ i j, basis (program base) i j → S i j)
    (sub : ∀ i j, S i j → links u cold p i j) :
    (∃ T, WorksFor u cold p S C T) ↔ ForwardFor u cold p S C ∧ Compatible u cold p C := by
  constructor
  · rintro ⟨T,ok⟩
    exact selectedNeeds u cold p S C keep sub ok
  rintro ⟨fwd,agree⟩
  exact ⟨_,selectedWorks u cold p S C keep sub fwd agree⟩

theorem forwardRead (keep : ∀ i j, basis (program base) i j → S i j)
    (sub : ∀ i j, S i j → links u cold p i j)
    (posted : ∀ (x : p.Written) (f : F), S (pull p x.val f) (deposit p x f)) :
    ForwardFor u cold p S C ↔ ∀ a, C a → ByRead p a := by
  constructor
  · intro fwd a ma
    have g := linksGenerate u cold p
    have valid := (leastRun u cold g (linksSub u cold p)).1.valid
    apply window_needs u cold p a g valid
    intro i j _ _ path
    change Chain (links u cold p) i j at path
    refine path.coarse (s := trial a) ?_
    rintro x y (loc|d)
    · exact fwd a ma x y (keep x y loc)
    cases d with
    | post x f => exact fwd a ma _ _ (posted x f)
    | _ => exact Nat.le_refl _
  exact fun bound a ma i j h => coarseLinks u.bytes cold p a (bound a ma) i j (sub i j h)

theorem selectedPost_iff (keep : ∀ i j, basis (program base) i j → S i j)
    (sub : ∀ i j, S i j → links u cold p i j)
    (posted : ∀ (x : p.Written) (f : F), S (pull p x.val f) (deposit p x f)) :
    (∃ T, WorksFor u cold p S C T) ↔ (∃ T, Works u cold p C T) := by
  rw [selectedOrder_iff u cold p S C keep sub,forwardRead u cold p S C keep sub posted,common_iff]

#assert_proof_axioms envelopeForward
#assert_proof_axioms tiedPath
#assert_proof_axioms selectedWorks
#assert_proof_axioms selectedNeeds
#assert_proof_axioms selectedOrder_iff
#assert_proof_axioms forwardRead
#assert_proof_axioms selectedPost_iff
#print axioms selectedOrder_iff
#print axioms selectedPost_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
