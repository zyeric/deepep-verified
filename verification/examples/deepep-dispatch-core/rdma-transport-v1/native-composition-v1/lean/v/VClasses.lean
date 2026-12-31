import VSplit

/-! Minimal output partition for the three yes/no questions. This
does not identify states under arbitrary subsequent input letters. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a a' : Input} {u : Run a} {v : Run a'} {d e c c' : D} {n j : Nat}

def Answers (u : Run a) (c d : D) (n : Nat) (v : Run a') (c' e : D) (j : Nat) : Prop :=
  (Exact u c d n ↔ Exact v c' e j) ∧
  (CanFinish .history u c d n ↔ CanFinish .history v c' e j) ∧
  (CanFinish .fresh u c d n ↔ CanFinish .fresh v c' e j)

theorem minimal (init : u.state 0 = World.initial a) (other : v.state 0 = World.initial a')
    (c d n c' e j) :
    classify u d n = classify v e j ↔ Answers u c d n v c' e j := by
  unfold Answers Exact
  rw [iffReads _ init,iffReads _ other,←viable_iff init,←viable_iff other,
    ←viable_iff init,←viable_iff other]
  constructor
  · intro same
    obtain ⟨f,h,t,b⟩ := classes u d n
    obtain ⟨f',h',t',b'⟩ := classes v e j
    rw [same] at f h t b
    have h1 : Viable .fresh u d n → Viable .history u d n := weaken
    have h2 : Viable .fresh v e j → Viable .history v e j := weaken
    have y : Viable .history u d n → Reads u d n := And.left
    have z : Viable .history v e j → Reads v e j := And.left
    grind
  · rintro ⟨p,g,f⟩
    have pre := (checkPrefix_iff u d n).trans (p.trans (checkPrefix_iff v e j).symm)
    unfold classify
    simp only [pre,g,f]

namespace Four
open SplitVote
def atIndex : Class → Nat
  | .fresh => 8
  | .needsOld => 9
  | .trapped => 23
  | .inexact => 25

theorem realized (k : Class) : classify run 0 (atIndex k) = k := by
  have replay (i : Nat) : Reads run 0 i ↔ i ≤ 24 :=
    (iffReads _ rfl 0 0 i).symm.trans (impossible.sharp 0 i)
  cases k with
  | fresh => exact (classes ..).1.mpr ((Split.freshCuts _).mpr (by decide))
  | needsOld =>
    apply (classes ..).2.1.mpr
    rw [Split.oldCuts,Split.freshCuts]
    decide
  | trapped =>
    apply (classes ..).2.2.1.mpr
    rw [replay,Split.oldCuts]
    decide
  | inexact =>
    apply (classes ..).2.2.2.mpr
    rw [replay]
    decide

/-- Any encoding answering all three questions needs four distinct values,
already on a single input and a single run. -/
theorem lower {β : Type} (encode : Nat → β)
    (faithful : ∀ i j, encode i = encode j → Answers run 0 0 i run 0 0 j) :
    ∀ x y : Class, encode (atIndex x) = encode (atIndex y) → x = y := by
  intro x y same
  have eq := (minimal (u := run) (v := run) rfl rfl 0 0 _ 0 0 _).mpr (faithful _ _ same)
  rwa [realized,realized] at eq

end Four

/-- On a fair run, checking every cut for historical extendibility is
equivalent to exactness on the specified run. One viable cut alone need not imply this. -/
theorem allCutsExact (init : u.state 0 = World.initial a) (fair : u.Fair) (c d) :
    (∀ n, Viable .history u d n) ↔ Nonempty (Stream u c d) := by
  rw [streamIff _ init]
  constructor
  · exact fun h i => (h (i+1)).1 i (Nat.lt_succ_self _)
  intro every n
  obtain ⟨j,done⟩ := fair.terminates
  have same : Same u u n := ⟨rfl,fun _ _ => rfl⟩
  exact necessary init same (by intro e; contradiction) (Nat.le_max_left n j)
    (done _ (Nat.le_max_right n j)) (fun i _ => every i)

#assert_proof_axioms minimal
#assert_proof_axioms Four.lower
#assert_proof_axioms allCutsExact
end Q1.Progress.Viability
