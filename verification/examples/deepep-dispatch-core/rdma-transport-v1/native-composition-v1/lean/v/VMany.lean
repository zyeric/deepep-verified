import VSteps

/-! No disjointness outside the actual World.advance rules is assumed.
Repair selected domains in succession, leaving all other scanners alone. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u : Run a} {m : Mode} {d e : D} {n k : Nat}

def select (m : Mode) (take : D → Bool) (x : World) (d : D) : List Attempt :=
  if take d then repair m x d else []

def channelCode (m : Mode) (take : D → Bool) (x : World) :=
  select m take x 0 ++ select m take x 1

theorem selectBound (m take x d) : (select m take x d).length ≤ 15 := by
  unfold select
  split
  · exact short _ _ _
  · decide

theorem channelBound (m take x) : (channelCode m take x).length ≤ 30 := by
  rw [channelCode,List.length_append]
  exact Nat.add_le_add (selectBound _ _ _ _) (selectBound _ _ _ _)

structure Side (m : Mode) (u : Run a) (take : D → Bool) (d : D) (n k : Nat) : Prop where
  ready : take d = true → Aligned (board u d (n+k))
  quiet : ∀ e, e ≠ d → board u e (n+k) = board u e n ∧
    (u.state (n+k)).ports = (u.state n).ports
  steps : ∀ i, n ≤ i → i < n+k → Interior u i ∧ Simple m u i

theorem side (init : u.state 0 = World.initial a) {take : D → Bool}
    (ok : take d = true → Prepared m (u.state n) d)
    (hit : At u.offer n (select m take (u.state n) d)) :
    Side m u take d n (select m take (u.state n) d).length := by
  cases on : take d with
  | false =>
    rw [select,on,ite_eq_right (by decide : ¬false = true)]
    exact ⟨fun h => False.elim (by rw [on] at h; contradiction),fun _ _ => ⟨rfl,rfl⟩,
      fun _ lo hi => False.elim (by simp at hi; omega)⟩
  | true =>
    simp only [select,on,↓reduceIte] at hit ⊢
    have h := repairWorks (stopped init d n) (ok on) hit
    exact ⟨fun _ => h.result,fun _ ne => h.others ne,
      fun i lo hi => ⟨(h.moves i lo hi).2.1,(h.moves i lo hi).2.2.1⟩⟩

structure Interval (m : Mode) (u : Run a) (take : D → Bool) (n k : Nat) : Prop where
  aligned : ∀ d, take d = true → Aligned (board u d (n+k))
  steps : ∀ i, n ≤ i → i < n+k → Interior u i ∧ Simple m u i

theorem channelWorks (init : u.state 0 = World.initial a) {take : D → Bool}
    (ok : ∀ d, take d = true → Prepared m (u.state n) d)
    (hit : At u.offer n (channelCode m take (u.state n))) :
    Interval m u take n (channelCode m take (u.state n)).length := by
  unfold channelCode at hit ⊢
  obtain ⟨a0,a1⟩ := hit.append
  have f0 := side init (ok 0) a0
  let i := n + (select m take (u.state n) 0).length
  have rest : (u.state i).scan 1 = (u.state n).scan 1 ∧ (u.state i).ports = (u.state n).ports :=
    f0.quiet 1 (by decide)
  have eq : select m take (u.state i) 1 = select m take (u.state n) 1 := by
    unfold select repair
    rw [rest.1,rest.2]
  have avail : take 1 = true → Prepared m (u.state i) 1 := by
    unfold Prepared
    rw [rest.1,rest.2]
    exact ok 1
  rw [←eq] at a1
  have f1 := side init avail a1
  rw [eq] at f1
  rw [List.length_append]
  constructor
  · intro d on
    rw [←Nat.add_assoc]
    rcases two d with rfl | rfl
    · rw [(f1.quiet 0 (by decide)).1]
      exact f0.ready on
    exact f1.ready on
  · intro j lo hi
    by_cases h : j < i
    · exact f0.steps j lo h
    exact f1.steps j (by omega) (by unfold i; omega)

#assert_proof_axioms channelWorks
#assert_proof_axioms channelBound
end Q1.Progress.Viability
