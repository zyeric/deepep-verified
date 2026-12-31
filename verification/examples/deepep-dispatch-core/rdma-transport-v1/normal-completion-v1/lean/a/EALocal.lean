import VLoss
import VJointClient

/-! The language of monitored prefixes. A step is the original tick,
including failed attempts and unused candidate samples. The last flag
check observes only that tick and the pre/post scanners. -/
namespace Q1.Progress.Evening
open CreditBridge CreditBridge.Lift Viability
open N9.CoordinatorWindow.Projected (activeLane)
open Extra.Fifo (applied report)
variable {a : Input} {u : Run a} {l : Launch} {v : Pair.Trace l} {d : D} {i n : Nat}

def Allow (u : Run a) (d : D) (i : Nat) := ReadAt u d i ∧ ¬SplitAtLast u d i
def Prefix (u : Run a) (d : D) (n : Nat) := ∀ i, i < n → Allow u d i
def Guard (v : Pair.Trace l) (i : Nat) := ∀ c d, Allow (v.channel c) d i
def Reach (v : Pair.Trace l) (n : Nat) := ∀ i, i < n → Guard v i

theorem succ_iff (init : u.state 0 = World.initial a) (d i) :
    Viable .history u d (i+1) ↔ Viable .history u d i ∧ Allow u d i := by
  constructor
  · intro h
    refine ⟨historyClosed init (Nat.le_succ _) h,h.1 i (Nat.lt_succ_self _),?_⟩
    rintro ⟨_,_,after,no⟩
    rcases ((historyTest _ _ _).mp h).2 with ok | small
    · exact no ok
    · omega
  · rintro ⟨prev,ok,no⟩
    apply Classical.byContradiction
    intro lost
    have first : First .history u d (i+1) :=
      ⟨lost,fun j lt => historyClosed init (Nat.le_of_lt_succ lt) prev⟩
    exact no (((historyAlarm init).mp first).2.resolve_left (fun bad => bad ok))

theorem prefix_iff (init : u.state 0 = World.initial a) (d n) :
    Prefix u d n ↔ Viable .history u d n := by
  induction n with
  | zero =>
    constructor
    · intro _
      refine ⟨fun i lt => False.elim (Nat.not_lt_zero _ lt),.inl ?_⟩
      rw [init]
      exact whenEmpty rfl rfl
    · exact fun _ i lt => False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [succ_iff init,←ih]
    exact ⟨fun h => ⟨fun i hi => h i (by omega),h n (Nat.lt_succ_self _)⟩,
      fun h i hi => if eq : i = n then eq.symm ▸ h.2 else h.1 i (by omega)⟩

theorem reach_iff (init : v.state 0 = Pair.initial l) (n) :
    Reach v n ↔ PairTest .history v (fun _ _ => true) n :=
  ⟨fun h c d _ => (prefix_iff (congrFun init c) d n).mp (fun i lt => h i lt c d),
   fun h i lt c d => (prefix_iff (congrFun init c) d n).mpr (h c d rfl) i lt⟩

theorem snoc (v : Pair.Trace l) (n) : Reach v (n+1) ↔ Reach v n ∧ Guard v n :=
  ⟨fun h => ⟨fun i hi => h i (by omega),h n (Nat.lt_succ_self _)⟩,
   fun h i hi => if eq : i = n then eq.symm ▸ h.2 else h.1 i (by omega)⟩

theorem reads (h : Reach v n) (c d) : Reads (v.channel c) d n :=
  fun i hi => (h i hi c d).1

theorem safeClose (init : u.state 0 = World.initial a) (h : Prefix u d i)
    (full : (board u d i).cursor = 8) : Votes (board u d i) := by
  have pre := ((historyTest _ _ _).mp ((prefix_iff init d i).mp h)).2
  have ok : Compatible (board u d i) := pre.resolve_right (by unfold phase; omega)
  intro s clear
  apply (Scanner.empty_iff _).mpr
  intro lane
  exact (ok s clear (by intro f held; have := possible u d init i f held; omega) lane).1

/-- The exact F2 interface observes these endpoint histories only.
The exit field in ReadAt is already discharged on monitored prefixes. -/
structure Endpoints (u : Run a) (d : D) (i : Nat) : Prop where
  credit : ∀ s w, Request u d s w i →
    ∃ j, j ≤ i ∧ applied u d s j = u.values i (.credit d s) (activeLane d)
  scan : ∀ s r, (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) →
    ∃ j, j ≤ i ∧ report u d s r j = raw u d s r i

theorem local_iff (init : u.state 0 = World.initial a) (h : Prefix u d i) :
    Allow u d i ↔ Endpoints u d i ∧ ¬SplitAtLast u d i :=
  ⟨fun k => ⟨⟨k.1.credit,k.1.scan⟩,k.2⟩,
   fun k => ⟨⟨k.1.credit,k.1.scan,fun _ _ full => safeClose init h full⟩,k.2⟩⟩

theorem charts (init : v.state 0 = Pair.initial l) (h : Reach v n) :
    Nonempty (Charts v (fun _ _ => true) n) :=
  chartsExist init ((reach_iff init n).mp h)

theorem advance (h : Guard v i) (c d) (p : Frozen (v.channel c) c d i) :
    ∃ q : Frozen (v.channel c) c d (i+1), ∀ j, (le : j ≤ i) →
      q.point j (Nat.le_succ_of_le le) = p.point j le := by
  obtain ⟨q,step⟩ := p.last.advance (h c d).1
  exact ⟨p.add q step,fun _ le => p.old q le⟩

#assert_proof_axioms prefix_iff
#assert_proof_axioms reach_iff
#assert_proof_axioms local_iff
#assert_proof_axioms advance
end Q1.Progress.Evening
