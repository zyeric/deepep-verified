import NWPoll

/-! Progress of a delivered prefix can be checked independently of the
last value observed by a poll. A prefix through cut j covers every
strict store through j, with no numerical continuity assumption. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent Program)
open Q1.Progress.Evening (AtRead Backed Birth monotone)
open Pulse (Node Reads Writes clock key number live source)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {c : D} {w : Word} {l : L} {n i j t : Nat} {a b r : Node}

abbrev Cursor := D → Word → L → Nat → Nat

structure Frontier (v : Pair.Trace B) (X : Execution Node Nat) (f : Cursor) : Prop where
  past : ∀ c w l i, f c w l i ≤ i
  grows : ∀ c w l i k, i ≤ k → f c w l i ≤ f c w l k
  acquire : ∀ c w l i, AtRead (v.channel c) i w l → ∀ j, 0 < j →
    Written v (.put c w j) → j ≤ f c w l i → X.cause (.put c w j) (.get c w i l)
  advance : ∀ c w l, Often v c w l → ∀ i, ∃ k, i ≤ k ∧ f c w l i < f c w l k

variable {f : Cursor}

theorem Frontier.reaches (g : Frontier v X f) (often : Often v c w l) (j : Nat) :
    ∃ i, j ≤ f c w l i := by
  induction j with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨i,le⟩ := ih
    obtain ⟨k,_,lt⟩ := g.advance _ _ _ often i
    exact ⟨k,Nat.lt_of_le_of_lt le lt⟩

theorem Frontier.arrives (g : Frontier v X f) : Arrivals v X := by
  intro c w l often j pos post
  obtain ⟨t,delivered⟩ := g.reaches often j
  exact ⟨t,fun i hi ask => g.acquire _ _ _ i ask j pos post
    (Nat.le_trans delivered (g.grows _ _ _ _ _ hi))⟩

theorem Frontier.lower (g : Frontier v X f) (s : Stream v X)
    (ask : AtRead (v.channel c) i w l) :
    w.value ((v.channel c).cut (f c w l i)) ≤ (v.channel c).values i w l := by
  obtain ⟨j,le,wr,eq⟩ := atState v c w (f c w l i)
  rw [← eq]
  exact s.atLeast (c := c) ask (Nat.le_trans le (g.past _ _ _ _)) wr
    (fun pos => g.acquire _ _ _ i ask j pos wr le)

/-- Retrospective witness only. The computation of a running cursor is
not allowed to inspect its own future. -/
def Held (v : Pair.Trace B) (X : Execution Node Nat)
    (c : D) (w : Word) (l : L) (i t : Nat) :=
  t ≤ i ∧ ∀ j, 0 < j → j ≤ t → Written v (.put c w j) →
    ∀ k, i ≤ k → AtRead (v.channel c) k w l → X.cause (.put c w j) (.get c w k l)

private theorem greatest (P : Nat → Prop) (z : P 0) (n : Nat) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ i, i ≤ n → P i → i ≤ j := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,z,fun _ le _ => le⟩
  | succ n ih =>
    by_cases hit : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,hit,fun _ le _ => le⟩
    obtain ⟨j,le,h,mx⟩ := ih
    exact ⟨j,Nat.le_succ_of_le le,h,fun i hi pi =>
      mx i (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi (fun e => hit (Eq.mp (congrArg P e) pi)))) pi⟩

private theorem lastHeld (v : Pair.Trace B) (X : Execution Node Nat)
    (c : D) (w : Word) (l : L) (i : Nat) :
    ∃ j, Held v X c w l i j ∧ ∀ t, Held v X c w l i t → t ≤ j := by
  have first : Held v X c w l i 0 :=
    ⟨Nat.zero_le _,fun _ pos le => (Nat.not_lt_of_ge le pos).elim⟩
  obtain ⟨j,_,ok,mx⟩ := greatest _ first i
  exact ⟨j,ok,fun _ h => mx _ h.1 h⟩

private theorem Held.later (h : Held v X c w l i t) {k} (le : i ≤ k) :
    Held v X c w l k t :=
  ⟨Nat.le_trans h.1 le,fun j p u wr r hr => h.2 j p u wr r (Nat.le_trans le hr)⟩

theorem eventuallyHeld (s : Arrivals v X) (often : Often v c w l) (t : Nat) :
    ∃ i, Held v X c w l i t := by
  induction t with
  | zero => exact ⟨0,Nat.zero_le _,fun _ pos le => (Nat.not_lt_of_ge le pos).elim⟩
  | succ t ih =>
    obtain ⟨i,old⟩ := ih
    have more : ∃ m, Written v (.put c w (t+1)) → ∀ k, m ≤ k →
        AtRead (v.channel c) k w l → X.cause (.put c w (t+1)) (.get c w k l) := by
      by_cases wr : Written v (.put c w (t+1))
      · obtain ⟨m,serv⟩ := s _ _ _ often _ (Nat.succ_pos _) wr
        exact ⟨m,fun _ => serv⟩
      exact ⟨0,fun e => (wr e).elim⟩
    obtain ⟨m,delivered⟩ := more
    refine ⟨max m (i+1),Nat.le_trans (Nat.succ_le_succ old.1) (Nat.le_max_right _ _),?_⟩
    intro j pos le post k hk ask
    rcases Nat.lt_or_eq_of_le le with lt|rfl
    · exact old.2 j pos (Nat.le_of_lt_succ lt) post k (by omega) ask
    exact delivered post k (by omega) ask

theorem frontier_iff (v : Pair.Trace B) (X : Execution Node Nat) :
    (∃ f, Frontier v X f) ↔ Arrivals v X := by
  refine ⟨fun ⟨_,g⟩ => g.arrives,?_⟩
  intro s
  let f : Cursor := fun c w l i => Classical.choose (lastHeld v X c w l i)
  have held (c w l i) : Held v X c w l i (f c w l i) :=
    (Classical.choose_spec (lastHeld v X c w l i)).1
  have largest (c w l i) : ∀ t, Held v X c w l i t → t ≤ f c w l i :=
    (Classical.choose_spec (lastHeld v X c w l i)).2
  refine ⟨f,fun c w l i => (held c w l i).1,?_,?_,?_⟩
  · exact fun c w l i k le => largest _ _ _ _ _ ((held c w l i).later le)
  · exact fun c w l i ask j pos wr le => (held c w l i).2 _ pos le wr _ (Nat.le_refl _) ask
  intro c w l often i
  obtain ⟨k,new⟩ := eventuallyHeld s often (f c w l i + 1)
  exact ⟨max i k,Nat.le_max_left _ _,largest _ _ _ _ _ (new.later (Nat.le_max_right _ _))⟩

#assert_proof_axioms Frontier.reaches
#assert_proof_axioms Frontier.arrives
#assert_proof_axioms Frontier.lower
#assert_proof_axioms eventuallyHeld
#assert_proof_axioms frontier_iff
#print axioms frontier_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
