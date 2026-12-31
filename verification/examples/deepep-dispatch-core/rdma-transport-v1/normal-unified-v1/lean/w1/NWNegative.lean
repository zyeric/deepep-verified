import LWExhibit
import LWExample
import W2RiseLive

/-! Minimality counts exact (event, time) constraints on a fixed consistent
execution. It does not count launches, tokens, events of the full graph, or
scheduler steps. Dropping a constraint leaves its event in the graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family Cone Past criterion)
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

section
variable {E A V : Type} {P : Program E A V} {X : Execution E V}
    {mark : E → Nat → Prop} {i j : E} {a b : Nat}

/-- A partial calendar on just one time layer always works, with empty
support allowed. This also gives the lower bound of two constraints. -/
theorem oneLayer (ok : Consistent P X) (t : Nat)
    (only : ∀ e k, mark e k → k = t) : ∃ seen, Family P X mark seen := by
  apply (criterion ok).mpr
  intro x y s r left right _
  exact Nat.le_of_eq ((only x s left).trans (only y r right).symm)

def pairMarks (i j : E) (a b : Nat) (e : E) (t : Nat) :=
  (e = i ∧ t = a) ∨ (e = j ∧ t = b)

/-- The full obstruction may involve a mixed RF/cause cone. Restricting
the *marks* to its endpoints gives an exact deletion test. -/
theorem deletion (ok : Consistent P X) (path : Cone P X i j) (late : b < a)
    (sub : ∀ e t, mark e t → pairMarks i j a b e t) :
    (∃ seen, Family P X mark seen) ↔ ¬ (mark i a ∧ mark j b) := by
  constructor
  · exact fun family both =>
      Nat.not_le_of_lt late ((criterion ok).mp family i j a b both.1 both.2 path)
  intro missing
  by_cases hit : mark i a
  · apply oneLayer ok a
    intro e t h
    rcases sub e t h with left | ⟨rfl,rfl⟩
    · exact left.2
    · exact False.elim (missing ⟨hit,h⟩)
  apply oneLayer ok b
  intro e t h
  rcases sub e t h with ⟨rfl,rfl⟩ | right
  · exact False.elim (hit h)
  · exact right.2

/-- Every failure has a two-mark core. Multiple times for a single
event are allowed here. The concrete dispatch case proves distinctness. -/
theorem coreIff (ok : Consistent P X) :
    (¬ ∃ seen, Family P X mark seen) ↔
      ∃ i j a b, mark i a ∧ mark j b ∧ b < a ∧ Cone P X i j := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    apply (criterion ok).mpr
    intro i j a b first second path
    exact Nat.le_of_not_lt (fun lt => none ⟨i,j,a,b,first,second,lt,path⟩)
  rintro ⟨i,j,a,b,first,second,lt,path⟩ family
  exact Nat.not_le_of_lt lt ((criterion ok).mp family i j a b first second path)

structure Critical (P : Program E A V) (X : Execution E V) (mark : E → Nat → Prop)
    (i j : E) (a b : Nat) : Prop where
  different : i ≠ j
  reverse : b < a
  edge : X.cause i j
  included : ∀ e t, pairMarks i j a b e t → mark e t
  impossible : ¬ ∃ seen, Family P X (pairMarks i j a b) seen
  subsets : ∀ keep : E → Nat → Prop, (∀ e t, keep e t → pairMarks i j a b e t) →
    ((∃ seen, Family P X keep seen) ↔ ¬ (keep i a ∧ keep j b))
  atCut : ∀ k, b < k → k ≤ a → ¬ ∃ live : E → Prop,
    Past X live ∧ (live i ↔ a < k) ∧ (live j ↔ b < k)

theorem critical (ok : Consistent P X) (first : mark i a) (second : mark j b)
    (lt : b < a) (edge : X.cause i j) : Critical P X mark i j a b := by
  have path : Cone P X i j := .cause edge (.refl j)
  refine ⟨?_,lt,edge,?_,?_,fun _ sub => deletion ok path lt sub,?_⟩
  · intro same
    subst j
    exact ok.causeIrrefl i edge
  · intro e t h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact first
    · exact second
  · exact (coreIff (mark := pairMarks i j a b) ok).mpr ⟨i,j,a,b,Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,lt,path⟩
  · rintro k after before ⟨live,past,x,y⟩
    exact Nat.not_lt_of_ge before (x.mp (past i j edge (y.mpr after)))

end

variable {n : Nat} {h : Provider Wrap.v n} {done : Wrap.v.Finished n}
    (q z : Supplied Wrap.input Wrap.fits h done)

/-- Even allowing a different choice of target event per observation,
this particular all-edge transport to a timed graph is impossible. No
injection, value or address equality is required of the proposed map. -/
def CarriesEdges :=
  ∀ i j a b, W2.Stamp q.source i a → W2.Stamp q.source j b →
    q.source.g.x.cause i j →
    ∃ x y, W2.Stamp z.source x a ∧ W2.Stamp z.source y b ∧
      Cone z.source.g.p z.source.g.x x y

def MinimalWrap :=
  ∀ c d, ∃ x y : Direct.Row Wrap.v d n, ∃ i j : Clocks,
    x.item.point.channel = c ∧ y.item.point.channel = c ∧
    x.r = 7 ∧ y.r = 7 ∧ x.item.point.index = 5 ∧ y.item.point.index = 9 ∧
    x.item.point.index % 4 = y.item.point.index % 4 ∧
    EveningC.At x i ∧ EveningC.At y j ∧ i.finish < j.copy ∧
    Actual Wrap.v d x.r (i.finish+1) x.item ∧
    ¬ Actual Wrap.v d y.r (i.finish+1) y.item ∧
    ¬ Wrap.v.Finished (i.finish+1) ∧
    ∀ f, Critical q.source.g.p q.source.g.x (W2.Stamp q.source)
      (q.source.write d y f) ((q.source.m d).writer x (.output f)) j.copy i.finish

theorem shrink (inv : W2.Inversion q) : MinimalWrap q := by
  intro c d
  obtain ⟨x,y,i,j,cx,cy,rx,ry,five,nine,slot,l,r,lt,old,absent,pending,each⟩ := inv c d
  exact ⟨x,y,i,j,cx,cy,rx,ry,five,nine,slot,l,r,lt,old,absent,pending,
    fun f => critical (mark := W2.Stamp q.source) q.source.g.ok (.fill y r f) (.emit x l f) lt (each f).1⟩

theorem noTransport (inv : MinimalWrap q) (fits : W2.FitsTime z.source) :
    ¬ CarriesEdges q z := by
  intro map
  obtain ⟨x,y,i,j,_,_,_,_,_,_,_,l,r,lt,_,_,_,each⟩ := inv 0 0
  obtain ⟨s,t,left,right,path⟩ :=
    map _ _ _ _ (.fill y r .domain) (.emit x l .domain) (each .domain).edge
  exact Nat.not_le_of_lt lt ((criterion (mark := W2.Stamp z.source) z.source.g.ok).mp fits s t _ _ left right path)

/-- The two graphs agree on the old observations. An exact prefix family
for the restored graph therefore cannot be pulled back merely by that
agreement, even at a single separating cut of the tiered graph. -/
theorem separation :
    ∃ m n, ∃ cut : Cut Wrap.v n, ∃ h : Provider Wrap.v n,
    ∃ a : Source Wrap.v n Wrap.input, ∃ q : Supplied Wrap.input Wrap.fits h cut.done,
    ∃ control : ControlAt Wrap.v m n,
      let z := W2.Rise.model Wrap.input Wrap.fits h cut.done
      ModelAt Wrap.input Wrap.fits h cut.done a q ∧ Timeline control q ∧
      MinimalWrap q ∧ ¬ W2.FitsTime q.source ∧ q.Agree z ∧
      W2.Rise.Flows z ∧ W2.Full.FirstAt control z ∧ W2.FitsTime z.source ∧
      ¬ CarriesEdges q z := by
  obtain ⟨m,n,cut,h,a,_,q,control,_,_,_,_,_,model,track,_,_,inv,bad,_⟩ := exhibit
  let z := W2.Rise.model Wrap.input Wrap.fits h cut.done
  have timed : W2.FitsTime z.source :=
    (W2.Rise.usable Wrap.input Wrap.fits h cut.done).2.2.1
  have both := W2.Rise.first Wrap.input Wrap.fits h cut.done control
  have small := shrink q inv
  exact ⟨m,n,cut,h,a,q,control,model,track,small,bad,q.agree z,both.1,both.2,timed,
    noTransport q z small timed⟩

theorem wrapSize : Within Wrap.B := (within_iff Wrap.B).mpr Wrap.fits

theorem wrapInput :
    (∀ c d s, wants Wrap.B d 7 s (Wrap.token c)) ∧
    Wrap.v.state 0 = Pair.initial Wrap.B ∧ Wrap.v.Fair ∧ ReadsLegal Wrap.v := by
  obtain ⟨_,n,cut,h,_⟩ := exhibit
  exact ⟨fun c d s => (Wrap.lookup c d s).1,cut.cold,
    (terminal_iff cut.cold).mpr ⟨n,cut.done,h⟩⟩

theorem smallInput :
    wants Probe.one 0 0 0 0 ∧ (DLayout.seed Probe.one).Routed ∧
    Probe.fast.state 0 = Pair.initial Probe.one ∧ Probe.fast.Fair ∧ ReadsLegal Probe.fast :=
  ⟨Probe.sample.1,Probe.sample.2.1,necessary Probe.nonempty⟩

#assert_proof_axioms oneLayer
#assert_proof_axioms deletion
#assert_proof_axioms coreIff
#assert_proof_axioms critical
#assert_proof_axioms shrink
#assert_proof_axioms noTransport
#assert_proof_axioms separation
#assert_proof_axioms wrapSize
#assert_proof_axioms wrapInput
#assert_proof_axioms smallInput
#print axioms separation
#print axioms smallInput
end Q1.Progress.Output.Dispatch.Late.Night
