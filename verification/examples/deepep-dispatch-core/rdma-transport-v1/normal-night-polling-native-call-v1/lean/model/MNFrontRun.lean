import MNFrontExact
import LWFairness

/-! One channel/word/lane at a time. Only weak delivery of a
persistently enabled write and admission of actual polls are used.
An optional fixed finite blackout controller witnesses the converse. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
variable {a : Input} {u : Run a} {w : Word} {l : L} {i j k : Nat} {f : Nat → Nat}
variable {B : Launch} {v : Pair.Trace B}

def All (v : Pair.Trace B) :=
  ∀ c w l, Queue (v.channel c) w l

theorem All.settled (all : All v) : SettledSamples v :=
  settledOfVisible (fun c => visibility (all c))

theorem all_iff (cold : v.state 0 = Pair.initial B) :
    All v ↔ SettledSamples v :=
  ⟨All.settled,fun done c =>
    (visible_iff _ (Native.coldChannel v cold c)).mp (visibleOfNoStale done.noStale c)⟩

def Delayed (v : Pair.Trace B) (n : Nat) :=
  ∀ c w l, Admits (v.channel c) w l (schedule (v.channel c) w l n)

theorem Delayed.all {n : Nat} (h : Delayed v n) : All v :=
  fun c w l => ⟨_,discipline _ w l n,service _ w l n,h c w l⟩

/-- There is one blackout duration for the entire finite product.
The proof of existence uses a stabilization bound. The controller,
once parameterized, does not ask about future choices. -/
theorem uniform_iff (cold : v.state 0 = Pair.initial B) :
    SettledSamples v ↔ ∃ n, Delayed v n := by
  constructor
  · rintro ⟨n,ok⟩
    refine ⟨n,?_⟩
    intro c key lane
    apply realize _ key lane n (Native.coldChannel v cold c)
    intro t ge ask
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,p,low⟩ := explicitStale (v := v) (c := c) ask ne
    exact Nat.ne_of_lt low (ok t ge c key lane x p)
  rintro ⟨_,q⟩
  exact q.all.settled

/-- A cursor that never advances meets every cold admission.
All words can be handled by the same such cursor independently of
source legality, including on executions that never terminate. -/
theorem frozen (cold : u.state 0 = World.initial a) (key : Word) (lane : L) :
    Cursor u key lane (fun _ => 0) ∧ Admits u key lane (fun _ => 0) := by
  have idle : Cursor u key lane (fun _ => 0) := ⟨rfl,fun _ => .inl rfl⟩
  refine ⟨idle,(admits_iff idle).mpr ?_⟩
  intro t _
  simp only [Run.cut,cold,Q1.Progress.Evening.Interval.zero]
  exact Nat.zero_le _

/-- A recurring zero response rules out *any* past advance of an
admitted cursor. This conclusion refers to the proposed implementation
model for propagation, independently of whether the read has a source. -/
theorem disabled (h : Cursor u w l f) (ok : Admits u w l f)
    (zero : ∀ n, ∃ t, n ≤ t ∧ AtRead u t w l ∧ u.values t w l = 0) :
    ∀ n, f n = 0 := by
  intro n
  obtain ⟨t,ge,hit,val⟩ := zero n
  have lim := (admits_iff h).mp ok t hit
  rw [val] at lim
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_not_gt
  intro pos
  have rise := h.version t 0 (Nat.lt_of_lt_of_le pos (h.mono ge))
  exact Nat.not_lt_of_ge (Nat.le_trans lim (Nat.zero_le _)) rise

#assert_proof_axioms All.settled
#assert_proof_axioms all_iff
#assert_proof_axioms Delayed.all
#assert_proof_axioms uniform_iff
#assert_proof_axioms frozen
#assert_proof_axioms disabled
#print axioms All.settled
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
