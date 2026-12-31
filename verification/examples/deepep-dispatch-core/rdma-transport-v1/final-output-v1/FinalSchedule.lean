import FinalFlow
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Layout
variable {b : Frame} (h : Layout b) {g : Cut b} {f : Nat → Nat}
variable (x y : Body) (z : Old) (v : Values)

def ends (b : Frame) := ∀ j : J, 100*(100*b.s.ack (b.s.seen j)+90) < 100000001

include h
theorem flow (fin : ends b) (range : g.low ≤ g.high) :
    Flow b (lift g f x y z v) := by
  constructor
  · intro j l
    apply order x y z v range
    change 100*b.s.rx j (.header l 0) < baseTime b j + 20
    simp only [baseTime,Shape.rx,Four.lag];omega
  · intro j w
    apply order x y z v range
    exact Nat.lt_add_of_pos_right (by decide : 0 < 5)
  · intro j w;apply order x y z v range;exact Nat.add_lt_add_left (by decide : 5 < 10) _
  · intro j;apply order x y z v range;exact Nat.add_lt_add_left (by decide : 10 < 20) _
  · intro j w;apply order x y z v range;exact Nat.add_lt_add_left (by decide : 20 < 25) _
  · intro j w;apply order x y z v range;exact Nat.add_lt_add_left (by decide : 25 < 40) _
  · intro j w;apply order x y z v range;exact Nat.add_lt_add_left (by decide : 40 < 500) _
  · intro j;apply order x y z v range;exact Nat.add_lt_add_left (by decide : 500 < 550) _
  · intro j m;apply order x y z v range
    change 100*b.s.rx j (.header 0 m) < baseTime b j + 60
    simp only [baseTime,Shape.rx,Four.lag];omega
  · intro j k;apply order x y z v range
    change 100*b.s.rx j (.idx k) < baseTime b j + 460
    simp only [baseTime,Shape.rx,Four.lag];omega
  · intro j k;apply order x y z v range
    change 100*b.s.rx j (.idx k) < baseTime b j + 470
    simp only [baseTime,Shape.rx,Four.lag];omega
  · intro j k;apply order x y z v range
    change 100*b.s.rx j (.wt k) < baseTime b j + 470
    simp only [baseTime,Shape.rx,Four.lag];omega
  · intro j a;apply order x y z v range
    change baseTime b j + 20 < baseTime b j + written (.out a)
    cases a <;> simp [written]
  · intro i j lt l
    refine order x y z v range ?_ (by intro n eq;cases eq;rfl)
    change baseTime b i + 550 < 100*b.s.rx j (.header l 0)
    have gap := h.sep lt
    simp only [baseTime,Shape.rx,Four.lag] at gap ⊢
    omega
  · intro j a;apply order x y z v range
    exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (limit (.out a)).2 (by decide : 470 < 550)) _
  · intro j
    exact order x y z v range (h.schedule j).2.1 (by intro n eq;cases eq;rfl)
  · intro i j lt w
    refine order x y z v range ?_ (by intro n eq;cases eq;rfl)
    exact Nat.lt_of_lt_of_le (h.sep lt) (Nat.sub_le _ 100)
  · intro j;apply order x y z v range;exact fin j
  · intro j a;apply order x y z v range;exact (by decide : 100000001 < 100000002)

def make (b : Frame) (Y : Execution Node Nat) (j : J) : Port → Nat
  | .tile w | .out (.x w) => Y.readValue (.dense (.load j (.x w)))
  | .out (.header m) => Y.readValue (.dense (.load j (.header 0 m)))
  | .out (.id k) => (b.s.result (Frame.right Y) j k).1
  | .out (.wt k) => (b.s.result (Frame.right Y) j k).2

theorem run (fin : ends b) (range : g.low ≤ g.high) (e : b.Joint x y (g.run x y f)) :
    let V := make b (g.run x y f)
    Run b x y z V (lift g f x y z V) := by
  refine ⟨consistent h e,e,h.flow x y z _ fin range,?_⟩
  intro j p
  cases p with
  | tile => rfl
  | out a => cases a <;> rfl

#assert_proof_axioms run
end Layout
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
