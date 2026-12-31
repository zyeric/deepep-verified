import BEndpointCut
import CreditTimeline

/-! Real client of the supplied projection. The four lists of F2 frames
are indexed by the very same pair clock, with both sources in each list.
A history verdict is available even when exact replay is impossible. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {v w : Pair.Trace B} {c d : D} {i n : Nat}
variable {p : List Choice} {z : Pair.State}

def Reads (v : Pair.Trace B) (n : Nat) :=
  ∀ c d, Lift.Reads (v.channel c) d n

def Exact (v : Pair.Trace B) (n : Nat) :=
  ∀ c d, Lift.Exact (v.channel c) c d n

def Admissible (v : Pair.Trace B) :=
  ∀ c d i, Lift.ReadAt (v.channel c) d i

def Compatible (z : Pair.State) :=
  ∀ c d, Lift.Compatible ((z c).scan d)

structure Lines (v : Pair.Trace B) where
  line : ∀ c d, Lift.Stream (v.channel c) c d

def Projected : Claim := PerChannel Lift.Slice

theorem stored (ran : Global B p z) : Projected B p z :=
  liftChannels (C := Lift.Slice) (fun c {_ _} step => CreditBridge.consume c step) ran

theorem same {a : Input} {u t : Run a} (h : CommonPast u t n) :
    Lift.Same u t n := ⟨h.states _ (Nat.zero_le _),h.offers⟩

theorem exactIff (cold : v.state 0 = Pair.initial B) (n : Nat) : Exact v n ↔ Reads v n :=
  ⟨fun h c d => ((CreditBridge.allCuts v cold c n).exactAt d).mp (h c d),
    fun h c d => ((CreditBridge.allCuts v cold c n).exactAt d).mpr (h c d)⟩

theorem inherits (h : Realizes v p) (g : Realizes w p) (ok : Reads v p.length) :
    Reads w p.length :=
  fun c d => (same (h.coincide g c)).reads (coldChannel v h.init c) (ok c d)

theorem backed (ok : Reads v n) : Endpoint.Accepts v n := by
  intro c i lt d s t ask
  exact (ok c d i lt).credit s (Input.warp t) (sameRequest.mpr ⟨t,rfl,ask⟩)

theorem exactWindow (h : Exact v n) (le : i ≤ n) : Exact v i := by
  intro c d
  obtain ⟨_,_,path⟩ := h c d
  obtain ⟨x,xs,rest,part,_⟩ := path.cut le
  exact ⟨x,xs,part⟩

theorem Lines.accepted (l : Lines v) : Admissible v :=
  fun c d i => ((l.line c d).point (i+1)).paired.reads i (Nat.lt_succ_self i)

noncomputable def paths (cold : v.state 0 = Pair.initial B) (ok : Admissible v) : Lines v :=
  ⟨fun c d => Lift.stream _ (coldChannel v cold c) c d (ok c d)⟩

theorem existsLines (cold : v.state 0 = Pair.initial B) :
    Nonempty (Lines v) ↔ Admissible v :=
  ⟨fun ⟨l⟩ => l.accepted,fun ok => ⟨paths cold ok⟩⟩

theorem linesIff (cold : v.state 0 = Pair.initial B) :
    Nonempty (Lines v) ↔ ∀ t, Exact v t := by
  rw [existsLines cold]
  exact ⟨fun h t => (exactIff cold _).mpr (fun c d i _ => h c d i),
    fun h c d i => (exactIff cold _).mp (h (i+1)) c d i (Nat.lt_succ_self i)⟩

theorem exactCurrent (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B)
    (fresh : ∀ c i, (v.channel c).values i = current ((v.channel c).cut i)) :
    Admissible v :=
  fun c d i => Lift.latest _ d (n := i+1) (coldChannel _ cold c)
    (fun k _ => fresh c k) i (Nat.lt_succ_self i)

theorem execute (B : Launch) : Admissible (Execute.actual B) := by
  apply exactCurrent _ rfl
  intro c i
  change ((Execute.actual B).state i c).values _ (((Execute.actual B).offer i).atChannel c) = _
  unfold Choice.atChannel
  split
  · exact World.latestValues _ _ _
  · exact World.latestValues _ _ _

theorem freshTape (cold : v.state 0 = Pair.initial B)
    (fresh : ∀ i, i < n → ∀ c l, ((v.offer i).atChannel c).sample l = none) :
    Reads v n ∧ Compatible (v.state n) := by
  have now (c : D) (i) (lt : i < n) : (v.channel c).values i = current ((v.channel c).cut i) := by
    funext word lane
    exact World.latestLane (v.state i c) (B.slice c) _ word lane (fresh i lt c lane)
  refine ⟨fun c d => Lift.latest _ d (coldChannel _ cold c) (now c),?_⟩
  intro c d
  apply Lift.Together.compatible
  change Lift.Together (CreditBridge.board (v.channel c) d n)
  apply Lift.together _ _ (coldChannel v cold c)
  intro i lt _ l k r
  rw [now c i lt]; rfl

#assert_proof_axioms stored
#assert_proof_axioms same
#assert_proof_axioms exactIff
#assert_proof_axioms inherits
#assert_proof_axioms backed
#assert_proof_axioms exactWindow
#assert_proof_axioms Lines.accepted
#assert_proof_axioms existsLines
#assert_proof_axioms linesIff
#assert_proof_axioms exactCurrent
#assert_proof_axioms execute
#assert_proof_axioms freshTape
end Q1.Progress.Native.Joint.Mapping
