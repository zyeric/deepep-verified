import EVMix

/-! If the current cut contains the past of every active edge, then
forming paths before or after cutting gives the very same execution.
In particular a path between two retained events cannot use a missing
intermediate event. Neither a fixed schedule nor total time is assumed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
open CommVerify.EventGraph (Execution)
open _root_.W2.Mask (Past)
set_option maxRecDepth 8192
set_option maxHeartbeats 4600000
variable {A B : Type} {X : Execution A Nat} {Z : Execution B Nat}
    {L : A → B → Prop} {R : B → A → Prop}
    {U : Nat → A → Prop} {V : Nat → B → Prop} {k : Nat}

def clip (s : A → Prop) (t : B → Prop) (edge : A → B → Prop) (a : A) (b : B) :=
  s a ∧ t b ∧ edge a b

local notation "crop" => _root_.W2.Mask.execution
local notation "both" => live U V k
local notation "full" => execution X Z L R
local notation "fromCut" => execution (crop X (U k)) (crop Z (V k))
  (clip (U k) (V k) L) (clip (V k) (U k) R)
local notation "step0" => blocks X.cause Z.cause L R
local notation "edge0" => blocks (Execution.cause (crop X (U k))) (Execution.cause (crop Z (V k)))
  (clip (U k) (V k) L) (clip (V k) (U k) R)

def Closed (X : Execution A Nat) (Z : Execution B Nat) (L : A → B → Prop) (R : B → A → Prop)
    (U : Nat → A → Prop) (V : Nat → B → Prop) (k : Nat) :=
  ∀ a b, blocks X.cause Z.cause L R a b → live U V k b → live U V k a

theorem Closed.past (h : Closed X Z L R U V k) : Past full both := by
  intro a b path
  exact path.least (fun i j => both j → both i) h (fun _ _ _ l r x => l (r x))

theorem clipEdge (a b : A ⊕ B) :
    edge0 a b ↔ both a ∧ both b ∧ step0 a b := by
  cases a <;> cases b <;> rfl

theorem Closed.path (h : Closed X Z L R U V k) (a b : A ⊕ B) :
    (crop full both).cause a b ↔ (fromCut).cause a b := by
  constructor
  · rintro ⟨_,stop,path⟩
    have all : both b → both a ∧ (fromCut).cause a b := by
      apply path.least (fun i j => both j → both i ∧ (fromCut).cause i j)
      · intro i j edge hit
        have hi := h i j edge hit
        exact ⟨hi,.one ((clipEdge i j).mpr ⟨hi,hit,edge⟩)⟩
      · intro i j l ij jl hit
        obtain ⟨hj,p⟩ := jl hit
        obtain ⟨hi,q⟩ := ij hj
        exact ⟨hi,q.chain p⟩
    exact (all stop).2
  intro path
  apply path.least (fun i j => both i ∧ both j ∧ (full).cause i j)
  · intro i j step
    obtain ⟨hi,hj,e⟩ := (clipEdge i j).mp step
    exact ⟨hi,hj,.one e⟩
  · intro i j l ij jl
    exact ⟨ij.1,jl.2.1,ij.2.2.chain jl.2.2⟩

theorem Closed.split (h : Closed X Z L R U V k) :
    crop full both = fromCut := by
  have co : (crop full both).coherence = (fromCut).coherence := by
    funext a b
    apply propext
    cases a <;> cases b
    · exact Iff.rfl
    · exact ⟨fun p => p.2.2,fun p => False.elim p⟩
    · exact ⟨fun p => p.2.2,fun p => False.elim p⟩
    · exact Iff.rfl
  have paths : (crop full both).cause = (fromCut).cause := by
    funext i j
    exact propext (h.path i j)
  exact congr (congrArg (Execution.mk (full).readsFrom (full).readValue) co) paths

#assert_proof_axioms Closed.past
#assert_proof_axioms clipEdge
#assert_proof_axioms Closed.path
#assert_proof_axioms Closed.split
#print axioms Closed.split
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
