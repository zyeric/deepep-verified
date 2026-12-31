import FinalGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

def written : Port → Nat
  | .tile _ => 5
  | .out (.x _) => 40
  | .out (.header _) => 60
  | .out (.id _) => 460
  | .out (.wt _) => 470

def time (b : Frame) : Evt → Nat
  | .prior _ => 0
  | .wr j p => baseTime b j + written p
  | .rd j (.tile _) => baseTime b j + 25
  | .rd _ (.out _) => 100000002
  | .step j .ready => baseTime b j + 10
  | .step j .issue => baseTime b j + 20
  | .step j .waited => baseTime b j + 500
  | .step j .joined => baseTime b j + 550
  | .finish => 100000001

def src : Evt → Evt
  | .rd j p => .wr j p
  | a => a

def coh (b : Frame) (u w : Evt) :=
  access u = .write ∧ access w = .write ∧ address b u = address b w ∧ time b u < time b w

namespace Layout
variable {b : Frame} (h : Layout b)
include h

omit h in
theorem limit (p : Port) : 0 < written p ∧ written p ≤ 470 := by
  cases p with
  | out f => cases f <;> simp [written]
  | tile => simp [written]

theorem uniqueTime {u w} (a : access u = .write) (c : access w = .write)
    (eq : address b u = address b w) (t : time b u = time b w) : u = w := by
  cases u <;> cases w <;> try contradiction
  · exact congrArg Evt.prior eq
  · rename_i j p
    have := (h.schedule j).1
    simp only [time] at t;omega
  · rename_i j p _
    have := (h.schedule j).1
    simp only [time] at t;omega
  · rename_i i p j q
    have same : p = q := congrArg Prod.snd eq
    subst q
    simp only [time] at t
    have e : i = j := by
      rcases Nat.lt_trichotomy i.val j.val with l|r|g
      · have := h.sep l;omega
      · exact Fin.ext r
      · have := h.sep g;omega
    rw [e]

theorem before {r} (a : access r = .read) : time b (src r) < time b r := by
  cases r <;> try contradiction
  rename_i j p
  have := (h.schedule j).2.2.2
  have := (limit p).2
  cases p <;> simp [time,src,written] at * <;> omega

theorem later {r w} (a : access r = .read) (c : coh b (src r) w) :
    time b r < time b w := by
  obtain ⟨oldwr,wr,eq,t⟩ := c
  cases r <;> try contradiction
  rename_i i p
  cases w <;> try contradiction
  rename_i j q
  have same : p = q := congrArg Prod.snd eq
  subst q
  simp only [src,time] at t
  have step : i.val < j.val := by
    apply Nat.lt_of_not_ge
    intro l
    rcases Nat.eq_or_lt_of_le l with e|g
    · rw [Fin.ext e] at t;omega
    have := h.sep g;omega
  cases p with
  | tile w => have := h.sep step;simp [time,written];omega
  | out f =>
    have := h.inject (show dst b i = dst b j from congrArg Prod.fst eq)
    subst j;omega

#assert_proof_axioms uniqueTime
#assert_proof_axioms later
end Layout
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
