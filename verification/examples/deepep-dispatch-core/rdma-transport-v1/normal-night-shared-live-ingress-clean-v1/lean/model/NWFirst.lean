import NWBorder

/-! A standalone comparison at k can include writes that took place
after a given load. Its guard consults the first missing version among
all releases. This version is unique and independent of k. Only its
presence in the cut needs to be tested. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent Program)
open Q1.Progress.Evening (AtRead Backed Birth monotone)
open Pulse (Node Reads Writes clock key number live source)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {c : D} {w : Word} {l : L} {n i j t : Nat} {a b r : Node}

variable {k : Nat}

def Outlying (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) (r a : Node) :=
  Writes v n a ∧ key a = key r ∧ 0 < clock a ∧ ¬ X.cause a r

def FirstMiss (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) (r a : Node) :=
  Outlying v n X r a ∧ ∀ b, Outlying v n X r b → clock a ≤ clock b

theorem firstMissOf (bad : Outlying v n X r b) :
    ∃ a, FirstMiss v n X r a ∧ clock a ≤ clock b := by
  suffices go : ∀ d, ∀ x, clock x = d → Outlying v n X r x →
      ∃ a, FirstMiss v n X r a ∧ clock a ≤ d from go _ b rfl bad
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x eq hit
    by_cases short : ∃ y, Outlying v n X r y ∧ clock y < d
    · obtain ⟨y,h0,lt⟩ := short
      obtain ⟨w,first,le⟩ := ih _ lt y rfl h0
      exact ⟨w,first,Nat.le_trans le (Nat.le_of_lt lt)⟩
    exact ⟨x,⟨hit,fun y e => Nat.le_trans (Nat.le_of_eq eq)
      (Nat.le_of_not_gt (fun lt => short ⟨y,e,lt⟩))⟩,Nat.le_of_eq eq⟩

theorem firstMissUnique (ha : FirstMiss v n X r a) (hb : FirstMiss v n X r b) : a = b :=
  Pulse.writerKey ha.1.1 hb.1.1 (ha.1.2.1.trans hb.1.2.1.symm)
    (Nat.le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1))

theorem firstMissAtBirth (rd : Reads v n r) :
    FirstMiss v n X r a ∧ clock a ≤ clock r ↔ Border v n X r a := by
  constructor
  · rintro ⟨⟨⟨wr,same,pos,no⟩,lo⟩,le⟩
    refine ⟨⟨wr,same,pos,(Pulse.beforeRequest wr rd same le).1,no⟩,?_⟩
    rintro b ⟨wb,keyb,pb,_,miss⟩
    exact lo b ⟨wb,keyb,pb,miss⟩
  rintro ⟨⟨wr,same,pos,lt,no⟩,lo⟩
  refine ⟨⟨⟨wr,same,pos,no⟩,?_⟩,Nat.le_of_lt lt⟩
  rintro b ⟨wb,keyb,pb,miss⟩
  rcases Nat.lt_or_ge (clock b) (clock r) with old|newer
  · exact lo b ⟨wb,keyb,pb,old,miss⟩
  exact Nat.le_trans (Nat.le_of_lt lt) newer

theorem alongCut {S0 : Node → Node → Prop}
    (next0 : ∀ x y, Adjacent v n x y → clock y ≤ k → S0 x y)
    (trans0 : ∀ x y z, S0 x y → S0 y z → S0 x z)
    (aa : Writes v n a) (bb : Writes v n b) (same : key a = key b)
    (pos : 0 < clock a) (lt : clock a < clock b) (seen : clock b ≤ k) : S0 a b := by
  have step := along (S0 := fun x y => clock x < clock y ∧ (clock y ≤ k → S0 x y))
    (fun x y h0 => ⟨h0.2.2.2.2.1,next0 x y h0⟩)
    (fun x y z left right => ⟨Nat.lt_trans left.1 right.1,fun live0 =>
      trans0 x y z (left.2 (Nat.le_trans (Nat.le_of_lt right.1) live0)) (right.2 live0)⟩)
    aa bb same pos lt
  exact step.2 seen

#assert_proof_axioms firstMissOf
#assert_proof_axioms firstMissUnique
#assert_proof_axioms firstMissAtBirth
#assert_proof_axioms alongCut
#print axioms firstMissAtBirth
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
