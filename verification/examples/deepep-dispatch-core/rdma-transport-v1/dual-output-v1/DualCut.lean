import DualGraph
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- Remove only cross-cut causal edges. Never reverse a read or a coherence pair.
structure Cut (b : Frame) where
  low : Nat
  high : Nat

namespace Cut
variable {b : Frame} (g : Cut b)

open Fused (Bank Ev)
def afterReport (s : Fin 2) (k : Nat) := decide (g.low < (b.p.t.visit s 7 k).report)
def afterHead (s : Fin 2) (t : Nat) :=
  decide (∃ i : Fin 32, b.p.t.head s i < t ∧ g.afterReport s i = true)

def hotAux : Ev → Bool
  | .cut _ id => decide (2000 ≤ id ∧ id < 2128)
  | .write (.report _ r) _ => r == 7
  | .read (.report s r) k t _ => (r == 7 && g.afterReport s k) || g.afterHead s t
  | .read (.retired _) _ t l => g.afterHead ⟨l%2,by omega⟩ t
  | .write (.back s) k => g.afterReport s k
  | .read (.wire ..) _ _ r | .read (.pub _) _ _ r => r == 7
  | _ => false
def hot : Node → Bool
  | .base (.nvl _) => false
  | .base (.aux u) => g.hotAux u
  | _ => true

def late (f : Nat → Nat) (u : Node) :=
  g.high < b.stamp f u ∨ (g.low < b.stamp f u ∧ g.hot u = true)
def link (f : Nat → Nat) (u v : Node) :=
  b.stamp f u < b.stamp f v ∧ (g.late f u → g.late f v)

noncomputable def run (x y : Body) (f : Nat → Nat) : Execution Node Nat :=
  { b.run x y f with cause := g.link f }

structure Valid : Prop where
  range : g.low ≤ g.high
  back : ∀ a, ∀ k : Fin 32, (b.p.t.visit a 7 k).sampled = k.val+1
  admit : ∀ a, ∀ i : Fin 64, 4 ≤ i.val →
    g.low < (b.p.t.visit a 7 (i.val/2-2)).report → g.high < b.p.t.host a i-5
  exit : g.high < (b.p.t.visit 0 7 0).last

variable {g} {f : Nat → Nat} {a c : Node}
theorem keep (lt : b.stamp f a < b.stamp f c)
    (pass : g.hot a = true → g.low < b.stamp f a → g.hot c = true ∨ g.high < b.stamp f c) :
    g.link f a c := by
  refine ⟨lt,?_⟩
  rintro (before|⟨before,yes⟩)
  · exact .inl (Nat.lt_trans before lt)
  rcases pass yes before with ok|out
  · exact .inr ⟨Nat.lt_trans before lt,ok⟩
  exact .inl out

theorem cold (lt : b.stamp f a < b.stamp f c) (no : g.hot a = false := by rfl) :
    g.link f a c := keep lt (by simp [no])
theorem into (lt : b.stamp f a < b.stamp f c) (yes : g.hot c = true := by rfl) :
    g.link f a c := keep lt (fun _ _ => .inl yes)
theorem past (lt : b.stamp f a < b.stamp f c) (out : g.high < b.stamp f c) :
    g.link f a c := keep lt (fun _ _ => .inr out)

theorem chain {d} (u : g.link f a c) (v : g.link f c d) : g.link f a d :=
  ⟨Nat.lt_trans u.1 v.1,fun late => v.2 (u.2 late)⟩
end Cut
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
