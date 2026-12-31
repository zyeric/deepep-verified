import NWPrefixIff

/-! C may be the full masked relation or a cut. The timestamp bound is
used only to restrict which endpoints can be inspected. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution)
open Pulse (Node Reads Writes key number clock source)

set_option maxRecDepth 16384
set_option maxHeartbeats 5500000

/-- The first actual write at this address strictly after t. It is
allowed to be much later than t+1 in the global schedule. -/
def NextWrite {B : Launch} (v : Pair.Trace B) (t : Nat) (b : Node) : Prop :=
  Written v b ∧ t < clock b ∧
    ∀ z, Written v z → key z = key b → t < clock z → clock z < clock b → False

def LimitAt {B : Launch} (v : Pair.Trace B) (b : Node) (t : Nat) : Prop :=
  (Written v b ∧ clock b = 0 ∧ t = 0) ∨ (Observed v b ∧ t = clock (source v b))

/-- The only per-address comparisons in C are (1) consecutive positive
writes, (2) the native writer of a read, and (3) a veto on the first
later writer of a read or the initializer. -/
structure Neighbors {B : Launch} (v : Pair.Trace B) (on : Nat → Prop) (C : Node → Node → Prop) : Prop where
  trans : ∀ {a b c}, C a b → C b c → C a c
  strict : ∀ a, ¬ C a a
  step : ∀ {a b}, on (clock b) → Written v a → 0 < clock a → key a = key b →
    NextWrite v (clock a) b → C a b
  sync : ∀ {r}, on (clock r) → Observed v r → C (source v r) r
  stop : ∀ {a b t}, on (clock a) → on (clock b) → key a = key b → LimitAt v b t → NextWrite v t a → ¬ C a b

variable {B : Launch} {v : Pair.Trace B} {on : Nat → Prop} {C : Node → Node → Prop}
    {a b r : Node} {t : Nat}

theorem nextUnique (p : NextWrite v t a) (q : NextWrite v t b) (loc : key a = key b) : a = b := by
  refine writtenEqual p.1 q.1 loc (Nat.le_antisymm ?_ ?_)
  · exact Nat.le_of_not_gt (p.2.2 b q.1 loc.symm q.2.1)
  exact Nat.le_of_not_gt (q.2.2 a p.1 loc p.2.1)

theorem neighborsOfBounds
    (tr : ∀ {a b c}, C a b → C b c → C a c)
    (strict : ∀ a, ¬ C a a)
    (need : ∀ {a b}, on (clock b) → Need v a b → C a b)
    (allowed : ∀ {a b}, Written v a → key a = key b → C a b → (book v).cause a b) :
    Neighbors v on C := by
  refine ⟨tr,strict,?_,?_,?_⟩
  · intro a b le wa pos loc next
    exact need le (.inl ⟨wa,next.1,loc,pos,next.2.1⟩)
  · intro r le rd
    exact need le (.inr ⟨rd,.inl rfl⟩)
  intro a b t _ _ loc lim next edge
  have h := (allowed next.1 loc edge).2.2
  rcases lim with ⟨wb,init,rfl⟩ | ⟨rd,rfl⟩
  · have lt := (h.resolve_right (fun x => Pulse.disjoint wb x.1)).2
    rw [init] at lt
    exact Nat.not_lt_zero _ lt
  exact Nat.not_le_of_gt next.2.1 (h.resolve_left (fun x => Pulse.disjoint x.1 rd)).2

namespace Neighbors
variable (h : Neighbors v on C)
    (down : ∀ {m n : Nat}, m < n → on n → on m)
include h down

theorem chain (endOn : on (clock b)) (order : (allIssues v).programOrder a b) :
    C a b := by
  induction dist : clock b - clock a using Nat.strongRecOn generalizing a b with
  | ind d ih =>
    obtain ⟨wa,wb,loc,pos,lt⟩ := order
    by_cases mid : ∃ z, Written v z ∧ key z = key b ∧ clock a < clock z ∧ clock z < clock b
    · obtain ⟨z,wz,same,lo,hi⟩ := mid
      exact h.trans
        (ih (clock z - clock a) (by omega) (a := a) (b := z)
          (down hi endOn) ⟨wa,wz,loc.trans same.symm,pos,lo⟩ rfl)
        (ih (clock b - clock z) (by omega) (a := z) (b := b)
          endOn ⟨wz,wb,same,Nat.lt_trans pos lo,hi⟩ rfl)
    exact h.step endOn wa pos loc
      ⟨wb,lt,fun z wz same lo hi => mid ⟨z,wz,same,lo,hi⟩⟩

theorem later (endOn : on (clock b)) (inRange : on (clock a)) (wa : Written v a) (loc : key a = key b)
    (lim : LimitAt v b t) (lt : t < clock a) : ¬ C a b := by
  induction d : clock a using Nat.strongRecOn generalizing a with
  | ind i ih =>
    intro edge
    by_cases mid : ∃ z, Written v z ∧ key z = key a ∧ t < clock z ∧ clock z < clock a
    · obtain ⟨z,wz,same,lo,hi⟩ := mid
      have before := h.chain down (a := z) inRange
        ⟨wz,wa,same,Nat.lt_of_le_of_lt (Nat.zero_le _) lo,hi⟩
      exact ih (clock z) (by omega) (a := z) (down hi inRange) wz (same.trans loc) lo rfl
        (h.trans before edge)
    exact h.stop inRange endOn loc lim ⟨wa,lt,fun z wz same lo hi => mid ⟨z,wz,same,lo,hi⟩⟩ edge

theorem lower (srcOn : ∀ {x y}, C x y → on (clock x))
    (endOn : on (clock b)) (need : Need v a b) : C a b := by
  rcases need with po | ⟨rd,rfl | po⟩
  · exact h.chain down endOn po
  · exact h.sync endOn rd
  have sync := h.sync endOn rd
  exact h.trans (h.chain down (srcOn sync) po) sync

theorem upper (srcOn : ∀ {x y}, C x y → on (clock x))
    (target : ∀ {x y}, C x y → on (clock y) ∧ Active v y)
    (wa : Written v a) (loc : key a = key b) (edge : C a b) :
    (book v).cause a b := by
  refine ⟨wa,loc,?_⟩
  obtain ⟨endOn,active⟩ := target edge
  rcases active with wb | rd
  · left
    refine ⟨wb,Nat.lt_of_not_ge ?_⟩
    intro le
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · have same := writtenEqual wa wb loc eq.symm
      subst b
      exact h.strict a edge
    by_cases init : clock b = 0
    · exact h.later down endOn (srcOn edge) wa loc (.inl ⟨wb,init,rfl⟩) (init ▸ lt) edge
    have back := h.chain down (a := b) (srcOn edge)
      ⟨wb,wa,loc.symm,Nat.pos_of_ne_zero init,lt⟩
    exact h.strict a (h.trans edge back)
  exact .inr ⟨rd,Nat.le_of_not_gt (fun lt =>
    h.later down endOn (srcOn edge) wa loc (.inr ⟨rd,rfl⟩) lt edge)⟩

end Neighbors
#assert_proof_axioms nextUnique
#assert_proof_axioms neighborsOfBounds
#assert_proof_axioms Neighbors.chain
#assert_proof_axioms Neighbors.later
#assert_proof_axioms Neighbors.lower
#assert_proof_axioms Neighbors.upper
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
