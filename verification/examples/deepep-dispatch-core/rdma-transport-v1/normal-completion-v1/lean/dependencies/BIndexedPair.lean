import BIndexed
import BCountedLines

namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {u v w : Pair.Trace B} {n : Nat}
  {p : List Choice} {z : Pair.State}

structure Window (v : Pair.Trace B) (n : Nat) where
  side : ∀ c d, Partial (v.channel c) c d n

def Lines.before (l : Lines v) (n : Nat) : Window v n :=
  ⟨fun c d => ⟨fun i _ => (l.line c d).point i,
    (l.line c d).initial,fun i _ => (l.line c d).follows i⟩⟩

def Unchanged (g : Window u n) (l : Lines v) :=
  ∀ c d i le, let p := (g.side c d).point i le
    let t := (l.line c d).point i
    t.atCut = p.atCut ∧ t.frames = p.frames

theorem joinAt (a : Realizes u p) (b : Realizes v p) (ok : Admissible v)
    (g : Window u p.length) : ∃ l : Lines v, Unchanged g l := by
  have side (c d) := (g.side c d).extend (same (a.coincide b c)) (ok c d)
  refine ⟨⟨fun c d => (side c d).choose⟩,?_⟩
  intro c d i le x y
  have h := (side c d).choose_spec i le
  exact ⟨congrArg Lift.Point.atCut h,congrArg Lift.Point.frames h⟩

theorem retainedAll (ran : Global B p z) (ok : Restorable B p z) :
    ∃ v m, FixedCompletion B p z v m ∧
      ∀ u : Pair.Trace B, Realizes u p → ∀ g : Window u p.length,
        ∃ l : Lines v, Unchanged g l ∧ ∀ i, p.length+m ≤ i → Settled v l i := by
  obtain ⟨v,m,cost⟩ := (fixedIff ran).mp ok
  have cold := cost.cost.execution.properties.cold
  refine ⟨v,m,cost,?_⟩
  intro u member g
  obtain ⟨l,held⟩ := joinAt member ⟨cold,cost.cost.execution.same⟩ cost.exact g
  exact ⟨l,held,fun i le => settle cold l (l.persistent cold cost.cost.ends i le).1.toEnd⟩

def Clear (v : Pair.Trace B) := ∀ i c l, ((v.offer i).atChannel c).sample l = none

theorem normal (B : Launch) : Clear (Execute.actual B) := by
  intro i c l
  unfold Choice.atChannel
  split <;> rfl

theorem Clear.full (h : Clear v) (cold : v.state 0 = Pair.initial B) : Admissible v :=
  fun c d i => (freshTape (n := i+1) cold (fun j _ => h j)).1 c d i (Nat.lt_succ_self _)

theorem Clear.allCuts (h : Clear v) (cold : v.state 0 = Pair.initial B) (n) :
    CanFinish B (tape v.offer n) (v.state n) :=
  (freshBefore (n := n) cold (fun j _ => h j)).2

theorem cleanFork {c e} (h : Joint.Fork B p z c e v w) (freshV : Clear v) : Clear w := by
  intro i d l
  by_cases early : i < p.length
  · have same := firstPart h.other.cold h.actual.properties.cold
      (h.other.saved.trans h.actual.same.symm) i early
    rw [same]
    exact freshV i d l
  · rw [h.other.choices _ (Nat.le_of_not_gt early)]
    unfold Choice.atChannel
    split <;> rfl

#assert_proof_axioms joinAt
#assert_proof_axioms retainedAll
#assert_proof_axioms normal
#assert_proof_axioms Clear.full
#assert_proof_axioms Clear.allCuts
#assert_proof_axioms cleanFork
end Q1.Progress.Native.Joint.Mapping
