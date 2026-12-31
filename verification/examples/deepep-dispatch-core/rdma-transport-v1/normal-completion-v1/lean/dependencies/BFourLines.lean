import BAnchor

/-! The same native execution works for every caller and every previously
chosen collection of four F2 frame prefixes on the retained tape. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {v w : Pair.Trace B} {n : Nat}
  {p : List Choice} {z : Pair.State}

structure Given (v : Pair.Trace B) (n : Nat) where
  point : ∀ c d, Lift.Point (v.channel c) c d n

theorem givenIff : Nonempty (Given v n) ↔ Exact v n := by
  constructor
  · rintro ⟨x⟩ c d
    exact ⟨_,_,(x.point c d).paired⟩
  intro ok
  have has (c d) : Nonempty (Lift.Point (v.channel c) c d n) := by
    obtain ⟨t,f,h⟩ := ok c d
    exact ⟨⟨t,f,h⟩⟩
  exact ⟨⟨fun c d => Classical.choice (has c d)⟩⟩

def Retains (l : Lines w) (x : Given v n) :=
  ∀ c d, let point := (l.line c d).point n
    point.atCut = (x.point c d).atCut ∧ point.frames = (x.point c d).frames

theorem anchor (a : Realizes v p) (b : Realizes w p) (ok : Admissible w)
    (x : Given v p.length) : ∃ l : Lines w, Retains l x := by
  have line (c d) := Anchor.through
    ((x.point c d).paired.transfer (same (a.coincide b c))) (ok c d)
  exact ⟨⟨fun c d => (line c d).choose⟩,fun c d => (line c d).choose_spec⟩

theorem Retains.more {l : Lines w} {x : Given v n} (r : Retains l x)
    (c d) (i) (le : n ≤ i) :
    let f := (l.line c d).point i
    ∃ rest, f.frames = (x.point c d).frames ++ rest ∧
      Lift.Segment (B.slice c) c d (x.point c d).atCut f.atCut rest := by
  obtain ⟨rest,eq,steps⟩ := (l.line c d).later le
  rw [(r c d).1] at steps
  rw [(r c d).2] at eq
  exact ⟨rest,eq,steps⟩

structure FixedCompletion (B : Launch) (p : List Choice) (z : Pair.State)
    (w : Pair.Trace B) (m : Nat) : Prop where
  cost : Potential.Costed B p z w m
  exact : Admissible w
  fixed : ∀ v : Pair.Trace B, Realizes v p → ∀ x : Given v p.length,
    ∃ l : Lines w, Retains l x ∧ ∀ j, p.length + m ≤ j → Completed w l j

theorem fixedCompletion {m} (cost : Potential.Costed B p z w m) (ok : Admissible w) :
    FixedCompletion B p z w m := by
  have cold := cost.execution.properties.cold
  refine ⟨cost,ok,?_⟩
  intro v past x
  obtain ⟨l,kept⟩ := anchor past ⟨cold,cost.execution.same⟩ ok x
  exact ⟨l,kept,l.persistent cold cost.ends⟩

theorem fixedIff (ran : Global B p z) : Restorable B p z ↔
    ∃ w m, FixedCompletion B p z w m := by
  rw [← criterion ran]
  constructor
  · rintro ⟨w,l,m,cost,_⟩
    exact ⟨w,m,fixedCompletion cost l.accepted⟩
  · rintro ⟨w,m,h⟩
    exact realize h.cost.execution h.exact

theorem remaining (ran : Global B p z) (ok : Fits B p) (ready : ReadyToResume z) :
    ∃ m, FixedCompletion B p z (extend B p) m := by
  obtain ⟨m,cost⟩ := Potential.costed (continuation ran)
  exact ⟨m,fixedCompletion cost (enabled ran ok ready)⟩

#assert_proof_axioms givenIff
#assert_proof_axioms anchor
#assert_proof_axioms Retains.more
#assert_proof_axioms fixedCompletion
#assert_proof_axioms fixedIff
#assert_proof_axioms remaining
end Q1.Progress.Native.Joint.Mapping
