import FinalLift
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

def item (j : J) (p : Port) := add (.wr j p)
def fetch (j : J) (p : Port) := add (.rd j p)
def point (j : J) (s : Step) := add (.step j s)
def sink (X : History) (j : J) (a : Field) := X.readValue (fetch j (.out a))

-- Required machine edges, not synthetic timestamps. Different lanes' TopK
-- stores do not have to precede lane zero's completion wait.
structure Flow (b : Frame) (X : History) : Prop where
  header : ∀ j l, X.cause (load j (.header l 0)) (point j .issue)
  fill : ∀ j w, X.cause (load j (.x w)) (item j (.tile w))
  ready : ∀ j w, X.cause (item j (.tile w)) (point j .ready)
  issue : ∀ j, X.cause (point j .ready) (point j .issue)
  pull : ∀ j w, X.cause (point j .issue) (fetch j (.tile w))
  store : ∀ j w, X.cause (fetch j (.tile w)) (item j (.out (.x w)))
  complete : ∀ j w, X.cause (item j (.out (.x w))) (point j .waited)
  waited : ∀ j, X.cause (point j .waited) (point j .joined)
  metaStore : ∀ j m, X.cause (load j (.header 0 m)) (item j (.out (.header m)))
  first : ∀ j k, X.cause (load j (.idx k)) (item j (.out (.id k)))
  filter : ∀ j k, X.cause (load j (.idx k)) (item j (.out (.wt k)))
  second : ∀ j k, X.cause (load j (.wt k)) (item j (.out (.wt k)))
  afterIssue : ∀ j a, X.cause (point j .issue) (item j (.out a))
  advance : ∀ i j : J, i.val < j.val → ∀ l, X.cause (point i .joined) (load j (.header l 0))
  joined : ∀ j a, X.cause (item j (.out a)) (point j .joined)
  refund : ∀ j, X.cause (point j .joined) (pay b j)
  reuse : ∀ i j : J, i.val < j.val → ∀ w, X.cause (point i .joined) (load j (.x w))
  returned : ∀ j, X.cause (pay b j) (add .finish)
  next : ∀ j a, X.cause (add .finish) (fetch j (.out a))

def data (b : Frame) (X : History) (j : J) : Port → Nat
  | .tile w => X.readValue (load j (.x w))
  | .out (.x w) => X.readValue (fetch j (.tile w))
  | .out (.header m) => X.readValue (load j (.header 0 m))
  | .out (.id k) => (b.s.result (Frame.right (down X)) j k).1
  | .out (.wt k) => (b.s.result (Frame.right (down X)) j k).2

structure Run (b : Frame) (x y : Body) (z : Old) (v : Values) (X : History) : Prop where
  ok : Consistent (program b x y z v) X
  joint : b.Joint x y (down X)
  flow : Flow b X
  computed : ∀ j p, v j p = data b X j p

namespace Layout
variable {b : Frame} (h : Layout b) {g : Cut b} {f : Nat → Nat}
variable (x y : Body) (z : Old) (v : Values)
include h

omit h in
theorem order (range : g.low ≤ g.high) {a c} (lt : tick (b:=b) f a < tick (b:=b) f c)
    (hot : ∀ n, c = embed n → g.hot n = true := by intros;contradiction) :
    (lift g f x y z v).cause a c := by
  refine ⟨lt,?_⟩
  intro step
  have low : g.low < tick (b:=b) f a := by
    cases a with
    | inr => exact step
    | inl n =>
      change g.late f n at step
      rcases step with t|t
      · exact Nat.lt_of_le_of_lt range t
      exact t.1
  have t := Nat.lt_trans low lt
  cases c with
  | inr => exact t
  | inl n => exact Or.inr ⟨t,hot n rfl⟩
end Layout
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
