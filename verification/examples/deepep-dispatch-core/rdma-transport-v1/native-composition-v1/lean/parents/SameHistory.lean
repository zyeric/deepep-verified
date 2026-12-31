import AHAuthorize

/-! Safety on every finite prefix of B's actual run. In particular, there
is no fairness premise and no chosen completion suffix. Later transitions
do not appear in any positive occurrence witness. -/
namespace Q1.Progress.CreditBridge
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open Extra.Fifo

variable {a : Input}

structure HistorySafe (u : Run a) (n : Nat) : Prop where
  replay : CommVerify.replay (World.tick a) ((List.range n).map u.offer)
    (World.initial a) = some (u.state n)
  here : AtCut a (u.state n)
  earlier : ∀ i, i ≤ n → AtCut a (u.state i)
  complete : ∀ d s r q, q < (atRow u d s r n).safe → Finished u d s r q n
  voted : ∀ i, i < n → ∀ d s m, At (issued u d s) i m → ∀ r, Voted u d s i r m
  payment : ∀ i, i < n → ∀ d s m, At (applied u d s) i m → ∀ q, q < m →
    Paid u d s q (i+1) m
  packing : ∀ i, i < n → ∀ s t, Pack u s t i → ∀ d, t ∈ a.tokens d s →
    ∀ q, q < a.ticket d s t → q % 4 = a.ticket d s t % 4 → Authority u d s t i q
  marking : ∀ i, i < n → ∀ d s j, Mark u d s i j → Installed u d s i j
  stopping : ∀ d r, ((u.state n).ports d r).retired = true →
    ∃ i, i < n ∧ u.event d r i = some (.retire (a.cfg d r).owner) ∧
      ∀ j, i < j → j < n → u.event d r j = none

theorem safe (u : Run a) (init : u.state 0 = World.initial a) (n : Nat) :
    HistorySafe u n := by
  refine ⟨by rw [←init]; exact u.path n,reachSafe (u.reached n),
    fun i _ => reachSafe (u.reached i),
    fun d s r _ done => finished u d s r init done,
    fun _ _ d s _ edge => ballot u d s init edge,
    fun _ _ d s _ edge _ lt => paid u d s init lt (Nat.le_of_eq edge.2.symm),
    fun _ _ s _ pack d hit _ old slot => authorized u d s init pack hit old slot,
    fun _ _ d s _ mark => installed u d s init mark,?_⟩
  intro d r stopped
  obtain ⟨i,lt,retire,rest⟩ := u.stopped (n := n) init d r stopped
  exact ⟨i,lt,retire,fun j early _ => rest j early⟩

theorem traceSafe {l : Launch} (v : Pair.Trace l) (init : v.state 0 = Pair.initial l) (n : Nat) :
    ∀ c, HistorySafe (v.channel c) n :=
  fun c => safe (v.channel c) (congrFun init c) n

theorem pairSafe {l : Launch} {x : Pair.State} (h : Pair.Reach l x) (c : D) :
    AtCut (l.slice c) (x c) := reachSafe (Pair.project h c)

#assert_proof_axioms safe
#assert_proof_axioms traceSafe
#assert_proof_axioms pairSafe
#print axioms safe
#print axioms traceSafe
end Q1.Progress.CreditBridge
