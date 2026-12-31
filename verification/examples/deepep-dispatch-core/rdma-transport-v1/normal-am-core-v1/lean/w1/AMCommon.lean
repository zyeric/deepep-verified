import AMNoSerial
import AMFlexible

/-! Quantifying over supplied executions is stronger than finding
one execution first. An admissible family of clocks admits a *single*
nonvacuous PO forcing every calendar on every consistent execution iff
no two clocks strictly disagree on any active pair. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Issue Event active)
open EveningC.SerialCut (program)
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (C : (Issue v → Nat) → Prop)
    {R : Event p → Event p → Prop}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "atTime" => raw u.bytes cold p

def Compatible :=
  ∀ a, C a → ∀ b, C b → ∀ i j, active base i → active base j →
    stamp (atTime a) i < stamp (atTime a) j → stamp (atTime b) i ≤ stamp (atTime b) j

def envelope (i j : Event p) :=
  links u cold p i j ∨ ∃ a, C a ∧ active base i ∧ active base j ∧
    stamp (atTime a) i < stamp (atTime a) j

def Works (R : Event p → Event p → Prop) :=
  Generates u cold p R ∧ (∃ X, Consistent (ordered (program base) R) X) ∧
    ∀ X, Consistent (ordered (program base) R) X → ∀ a, C a →
      (∀ k, Slice u cold a R X k) ∧ CalendarAt u cold a R X

theorem envelope_iff :
    Works u cold p C R ↔ Acyclic R ∧
      ∀ i j, envelope u cold p C i j → Chain R i j := by
  have h := _root_.W2.Stream.spans u.bytes cold p
  constructor
  · rintro ⟨g,⟨_,ok⟩,all⟩
    have safe := chain_free ok
    refine ⟨safe,?_⟩
    rintro i j (link|⟨a,mem,l,r,lt⟩)
    · exact g i j link
    exact ((allNoBack_iff (t := atTime a) h (generated u cold g) safe).mp
      (fun Y sat => (supplied_iff u cold a g sat).mp (all Y sat a mem))) i j l r lt
  rintro ⟨safe,cover⟩
  have g : Generates u cold p R := fun i j step => cover i j (.inl step)
  have cov := generated u cold g
  refine ⟨g,⟨_,tight h cov safe⟩,?_⟩
  intro X ok a mem
  apply (supplied_iff u cold a g ok).mpr
  exact (allNoBack_iff (t := atTime a) h cov safe).mpr (fun i j l r lt =>
    cover i j (.inr ⟨a,mem,l,r,lt⟩)) X ok

theorem envelope_mono (bound : ∀ a, C a → ByRead p a)
    (order : Compatible u cold p C) {b} (mem : C b) :
    ∀ i j, envelope u cold p C i j → stamp (atTime b) i ≤ stamp (atTime b) j := by
  rintro i j (link|⟨a,in0,l,r,lt⟩)
  · exact coarseLinks u.bytes cold p b (bound b mem) i j link
  exact order a in0 b mem i j l r lt

theorem envelope_path (bound : ∀ a, C a → ByRead p a)
    (order : Compatible u cold p C) {i j}
    (path : Chain (envelope u cold p C) i j) :
    Chain (links u cold p) i j ∨
      ∃ a, C a ∧ stamp (atTime a) i < stamp (atTime a) j := by
  induction path with
  | edge h =>
    rcases h with e|⟨a,mem,_,_,lt⟩
    · exact .inl (.edge e)
    exact .inr ⟨a,mem,lt⟩
  | join l r x y =>
    rcases x with x|⟨a,mem,lt⟩
    · rcases y with y|⟨a,mem,lt⟩
      · exact .inl (.join x y)
      exact .inr ⟨a,mem,Nat.lt_of_le_of_lt
        (l.coarse (s := atTime a) (envelope_mono u cold p C bound order mem)) lt⟩
    exact .inr ⟨a,mem,Nat.lt_of_lt_of_le lt
      (r.coarse (s := atTime a) (envelope_mono u cold p C bound order mem))⟩

theorem envelopeWorks (bound : ∀ a, C a → ByRead p a)
    (order : Compatible u cold p C) :
    Works u cold p C (envelope u cold p C) := by
  apply (envelope_iff u cold p C).mpr
  refine ⟨?_,fun _ _ e => .edge e⟩
  intro i path
  rcases envelope_path u cold p C bound order path with old|⟨_,_,lt⟩
  · exact EveningC.SerialCut.irrefl _ (old.clock (linksSub u cold p))
  exact Nat.lt_irrefl _ lt

theorem common_iff :
    (∃ S, Works u cold p C S) ↔
      (∀ a, C a → ByRead p a) ∧ Compatible u cold p C := by
  refine ⟨?_,fun ⟨bound,order⟩ => ⟨_,envelopeWorks u cold p C bound order⟩⟩
  rintro ⟨S,g,⟨X,ok⟩,all⟩
  have nb (a) (mem : C a) :=
    (supplied_iff u cold a g ok).mp (all X ok a mem)
  refine ⟨fun a mem => window_needs u cold p a g ok (nb a mem),?_⟩
  intro a ma b mb i j l r lt
  have cover := ((envelope_iff u cold p C).mp ⟨g,⟨X,ok⟩,all⟩).2
  exact nb b mb i j l r ((cover i j (.inr ⟨a,ma,l,r,lt⟩)).causal ok)

theorem oneClock (tick : Issue v → Nat) :
    (∃ S, Works u cold p (fun a => a = tick) S) ↔ ByRead p tick := by
  rw [common_iff]
  refine ⟨fun h => h.1 tick rfl,fun good => ⟨?_,?_⟩⟩
  · rintro a rfl
    exact good
  rintro a rfl b rfl i j _ _ lt
  exact Nat.le_of_lt lt

#assert_proof_axioms envelope_iff
#assert_proof_axioms envelope_mono
#assert_proof_axioms envelope_path
#assert_proof_axioms envelopeWorks
#assert_proof_axioms common_iff
#assert_proof_axioms oneClock
#print axioms common_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
