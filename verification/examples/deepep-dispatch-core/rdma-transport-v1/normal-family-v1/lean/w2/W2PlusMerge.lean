import W2PlusCells
import W2PlusAll

/-! Replace only the C masks of a calendar for the native sparse B.
The cross edges are checked, not assumed: all required operands and
their B emit are marked at the same receiver finish tick. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO W2PO.Sparse
open W2PO.Sparse.Window (Labels Label allRows simultaneous)
open _root_.W2.Mask (Past Backed Family Ends entire exactRestriction)
set_option maxRecDepth 32768
set_option maxHeartbeats 5800000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}

section Common
variable (g : Graph) (a : Source v n u)
    (s : Nat → (Collate.graph g a.g).E → Prop)
    (side : Nat → a.g.E → Prop)

def mix (k : Nat) : (Collate.graph g a.g).E → Prop
  | ⟨false,i⟩ => s k (Collate.device g a.g i)
  | ⟨true,i⟩ => side k i

theorem structural {previous : (Collate.graph g a.g).E → Nat → Prop}
    (prior : Family (Collate.graph g a.g).p (Collate.graph g a.g).x previous s)
    (inside : Guard a side) (mark : (Collate.graph g a.g).E → Nat → Prop)
    (ticks : ∀ e t, mark e t → ∀ k, mix g a s side k e ↔ t < k) :
    Family (Collate.graph g a.g).p (Collate.graph g a.g).x mark (mix g a s side) := by
  refine ⟨ticks,?_,?_,?_⟩
  · rintro i k le ⟨b,x⟩
    cases b
    · exact prior.grows i k le (Collate.device g a.g x)
    exact inside.grows i k le x
  · rintro k i j (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both b x y edge =>
      cases b
      · exact prior.past k _ _ (.inr (.both edge))
      exact inside.past k _ _ edge
  intro k
  apply (exactRestriction (Collate.graph g a.g).ok).mpr
  have back := (exactRestriction (Collate.graph g a.g).ok).mp (prior.check k)
  rintro ⟨b,x⟩
  cases b
  · exact back (Collate.device g a.g x)
  exact inside.backed k x

theorem allAt (inside : Guard a side) (k : Nat) (le : n ≤ k)
    (full : ∀ i, s k i) : ∀ e, mix g a s side k e := by
  rintro ⟨b,x⟩
  cases b
  · exact full _
  exact inside.full k le x
end Common

variable {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n}

def Combined (q : Supplied u fit h done) (e : q.source.g.E) (i : Nat) :=
  Labels q.placed e i ∨ Named q.source e i

def Complete (q : Supplied u fit h done) :=
  Ends q.source.g.p q.source.g.x (Combined q) n

theorem implies (q : Supplied u fit h done) (ok : Complete q) :
    FitsTime q.source ∧ Ends q.source.g.p q.source.g.x (Labels q.placed) n := by
  obtain ⟨s,w,finish⟩ := ok
  refine ⟨⟨s,⟨?_,w.grows,w.past,w.check⟩⟩,
    s,⟨fun i t hit => w.exactAt i t (.inl hit),w.grows,w.past,w.check⟩,finish⟩
  intro i t hit
  apply w.exactAt
  cases hit with
  | fill x l f => exact .inr ⟨_,x,_,l,.fill f,rfl,rfl⟩
  | emit x l f => exact .inl (allRows q _ x l f).2

section Combine
variable (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n) (a : Source v n u)
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => atCut h.cold done
local notation "g0" => shell b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "base0" => front b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "q0" => product fit h done a
local notation "z0" => InPlace.view base0 size0

theorem writerEq (d : D) (x : Direct.Row v d n) (f : F) :
    ((q0).source.m d).writer x (.output f) =
      (Stack.output ((top g0).inserted a.g z0) d).writer x (.output f) := by
  change (Stack.output ((z0).move (Device.embed (top g0) (bridge z0 a))) d).writer x (.output f) = _
  rw [Device.output]

theorem preserves {side : Nat → a.g.E → Prop} (ap : Guard a side) :
    Complete (product fit h done a) := by
  let q := q0
  let g := g0
  let z := z0
  obtain ⟨s,w,full⟩ := simultaneous fit h done a
  obtain ⟨_,_,_,_,_,_,_,_,test⟩ := consume fit h done a
  have tagged := ((test _ _).mp w).1
  let kept := mix g a s side
  have atMark (e : q.source.g.E) (i : Nat) (ev : Combined q e i) (k : Nat) :
      kept k e ↔ i < k := by
    rcases ev with ⟨lab,rfl,rfl⟩|⟨d,x,t,ln,op,rfl,rfl⟩
    · have here := w.exactAt _ _ ⟨lab,rfl,rfl⟩ k
      rcases lab with ⟨_,_,_,_,face⟩
      cases face <;> exact here
    have here := ap.named _ _ ⟨d,x,t,ln,op,rfl,rfl⟩ k
    cases op <;> exact here
  refine ⟨kept,(test _ _).mpr ⟨structural g a s side tagged ap _ atMark,?_⟩,?_⟩
  · intro k d x stage f used live
    obtain ⟨t,ln⟩ := line h.cold x.actual
    have when := atMark _ _ (.inl (allRows q d x ln f).2) k
    have late : t.finish < k := by
      apply when.mp
      rw [show (q.source.m d).writer x (.output f) =
        (Stack.output ((top g).inserted a.g z) d).writer x (.output f) from writerEq fit h done a d x f]
      exact live
    exact (ap.needed x ln stage f used k).mpr late
  intro k le
  have final := allAt g a s side ap k le (full k le).1
  exact ⟨final,entire final _ _⟩
end Combine

#assert_proof_axioms structural
#assert_proof_axioms allAt
#assert_proof_axioms implies
#assert_proof_axioms writerEq
#assert_proof_axioms preserves
#print axioms preserves
end Q1.Progress.Output.Dispatch.W2.Full
