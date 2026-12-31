import W2PlusSplit

/-! A single partially specified calendar, over every destination,
channel, reader, position, payload byte and output field together. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Reference (Parts Component)
open Chain (Reader ByteIx)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

inductive Face
  | hit (b : ByteIx)
  | emit (f : F)

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {b : Consumer.Both v n u}

structure Label (b : Consumer.Both v n u) where
  d : D
  c : D
  r : R
  row : PointAt b d c r
  face : Face

def Label.whenAt (z : Label b) : Nat :=
  match z.face with
  | .hit _ => z.row.ticks.copy
  | .emit _ => z.row.ticks.finish

theorem Label.small (z : Label b) : z.whenAt < n := by
  unfold whenAt
  cases z.face
  · exact Nat.lt_trans z.row.earlier z.row.inside
  exact z.row.inside

def Label.event {g : Graph} (z : Label b) (y : InPlace b g) : g.E :=
  match z.face with
  | .hit a => (y.received z.d).ingress (r := z.r) ⟨z.c,z.row.index⟩ a
  | .emit f => (y.received z.d).ev z.c z.r (.emit z.row.index f)

def Labels {g : Graph} (y : InPlace b g) (e : g.E) (i : Nat) :=
  ∃ z : Label b, e = z.event y ∧ i = z.whenAt

section Initial
variable {t : Parts (Consumer.plan b)} (norm : Parts.Normalized t)
    (ex : ∀ d c, Exact (t d c))

def pick (z : Label b) : (raw t).E :=
  match z.face with
  | .hit a => byte norm z.d z.c z.r z.row.index a
  | .emit f => out norm z.d z.c z.r z.row.index f

theorem keys (z : Label b) : key (pick norm z).1 = (z.d,z.c) := by
  rcases z with ⟨_,_,_,_,face⟩
  cases face <;> rfl

include ex in
theorem notStore (z : Label b) : NotPlaneStore (t := t) (pick norm z) := by
  rcases z with ⟨d,c,r,i,a|f⟩
  · exact byteAllowed norm ex d c r i.index a
  exact outAllowed norm d c r i.index f

include ex in
theorem split (x y : Label b) (lt : x.whenAt < y.whenAt) :
    Split (sparse norm).graph (pick norm x) (pick norm y) := by
  by_cases apart : (x.d,x.c) ≠ (y.d,y.c)
  · have test : key (pick norm x).1 ≠ key (pick norm y).1 := by
      rw [keys,keys]
      exact apart
    exact separatedKey norm test (notStore norm ex y) ex
  have pair : (x.d,x.c) = (y.d,y.c) := Classical.byContradiction apart
  have same := Prod.mk.inj pair
  have ok := notStore norm ex y
  have native := fun d c => (ex d c).toNative
  rcases x with ⟨d,c,r,i,f⟩
  rcases y with ⟨d',c',s,j,k⟩
  change d = d' ∧ c = c' at same
  obtain ⟨rfl,rfl⟩ := same
  cases f with
  | hit a =>
    refine separation norm ex _ _ ?_ (planeTarget norm native _ d c
      (Capture.origin (Consumer.plan b d) (r := r) ⟨c,i.index⟩).1 _) ok
    intro eq
    cases k with
    | hit l =>
      have rs := byteReader norm ex d c r s i.index j.index a l eq
      subst s
      have id := identity norm native d c r i.index j.index a l eq
      exact Nat.ne_of_lt lt (i.sameCopy j id)
    | emit k =>
      have bad : Component.ingress d c (Capture.origin (Consumer.plan b d) (r := r) ⟨c,i.index⟩).1 =
          .queue d c s := congrArg Sigma.fst eq
      cases bad
  | emit f =>
    cases k with
    | hit a =>
      refine outputBeforeHit norm ex d c r s i.index j.index f a ?_
      intro eq
      subst s
      exact i.gap j (Nat.lt_trans lt j.earlier)
    | emit g =>
      refine outputBeforeOutput norm ex d c r s i.index j.index f g ?_
      intro eq
      subst s
      exact i.gap j lt
end Initial

#assert_proof_axioms Label.small
#assert_proof_axioms keys
#assert_proof_axioms notStore
#assert_proof_axioms split
end Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
