import MNSourceWire
import MNSourcePort
import MNSourceP7

/-! All seven word families. Reconstruct the payload from the
original sender, FIFO, receiver or journal operation. Do not require
that operation to have changed the counter: a publishNvl with a
zero-sized batch can leave the value unchanged. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Writes
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
variable {B : Launch} {v : Pair.Trace B} {c : D} {w : Word} {i j n x : Nat}

def Commit {a : Input} (u : Run a) (i x : Nat) : Word → Prop
  | .credit d s => Applied u d s i x
  | .ready d s => Ready u d s i x
  | .published d s => Delivered u d s i x
  | .nvlHead d r => Released u d r i x
  | .nvlTail d r => u.event d r i = some (.publishNvl x)
  | .report d r s => u.Stores d r s i x
  | .retired d r => u.event d r i = some (.retire (a.cfg d r).owner) ∧ x = 1

theorem Commit.after {a : Input} {u : Run a} (h : Commit u i x w) :
    w.value (u.cut (i+1)) = x := by
  cases w with
  | credit d s => exact Applied.value h
  | ready d s => exact Ready.value h
  | published d s => exact Delivered.value h
  | nvlHead d r => exact Released.value h
  | nvlTail d r => exact publishValue h
  | report d r s => exact (u.storeProperties s x h).2.2.1
  | retired d r => exact (retireValue h.1).trans h.2.symm

theorem strict (cold : v.state 0 = Pair.initial B)
    (rise : w.value ((v.channel c).cut j) < w.value ((v.channel c).cut (j+1))) :
    Commit (v.channel c) j (w.value ((v.channel c).cut (j+1))) w := by
  cases w with
  | credit d s => exact appliedUp (u := v.channel c) (i := j) (d := d) (s := s) rise
  | ready d s => exact readyUp (u := v.channel c) (i := j) (d := d) (s := s) rise
  | published d s => exact deliveredUp (u := v.channel c) (i := j) (d := d) (s := s) rise
  | nvlHead d r => exact releasedUp (u := v.channel c) (i := j) (d := d) (r := r) rise
  | nvlTail d r => exact postedUp rise
  | report d r s =>
    exact ((reportWrite_iff (i := j+1) (j := j) (c := c) (d := d) (x :=
      (Word.report d r s).value ((v.channel c).cut (j+1))) cold r s).mp
      ⟨Pulse.signal_iff.mpr ⟨Nat.lt_succ_self _,rise⟩,rfl⟩).2
  | retired d r => exact retiredUp (Native.coldChannel v cold c) rise

/-- The strict versions admit an exact native timestamp, relative to
the common choice clock. The extra strictness excludes flat stores. -/
theorem version_iff (cold : v.state 0 = Pair.initial B) :
    (Pulse.Writes v i (.put c w (j+1)) ∧ Pulse.number v (.put c w (j+1)) = x) ↔
      j < i ∧ w.value ((v.channel c).cut j) < x ∧ Commit (v.channel c) j x w := by
  constructor
  · rintro ⟨write,payload⟩
    obtain ⟨lt,rise⟩ := Pulse.signal_iff.mp write
    change w.value ((v.channel c).cut (j+1)) = x at payload
    subst x
    exact ⟨lt,rise,strict cold rise⟩
  rintro ⟨lt,above,commit⟩
  exact ⟨Pulse.signal_iff.mpr ⟨lt,Nat.lt_of_lt_of_eq above commit.after.symm⟩,commit.after⟩

theorem commit_iff (cold : v.state 0 = Pair.initial B) :
    WordSource v i c w x ↔ x = 0 ∨ ∃ j, j < i ∧ Commit (v.channel c) j x w := by
  constructor
  · rintro ⟨j,put,eq⟩
    cases j with
    | zero =>
      have z : w.value ((v.channel c).cut 0) = x := eq
      rw [Run.cut,Native.coldChannel v cold c,Q1.Progress.Evening.Interval.zero] at z
      exact .inl z.symm
    | succ j =>
      obtain ⟨lt,_,hit⟩ := (version_iff cold).mp ⟨put,eq⟩
      exact .inr ⟨j,lt,hit⟩
  intro source
  apply wordSource_iff_seen.mpr
  rcases source with rfl | ⟨j,lt,hit⟩
  · exact seenInitial (Native.coldChannel v cold c)
  exact ⟨j+1,Nat.succ_le_of_lt lt,hit.after⟩

/-- Only strictly interior, explicit, actual proposals require a
witness. A nonzero payload must have been committed in an earlier
native attempt of the same channel and for exactly the requested word. -/
def Prior (v : Pair.Trace B) (n : Nat) :=
  ∀ i, i < n → ∀ c w l x, Proposed v i c w l x →
    acquireFloor v i c w < x → x < w.value ((v.channel c).cut i) →
    ∃ j, j < i ∧ (v.offer j).channel = c ∧ Commit (v.channel c) j x w

theorem prior_iff (cold : v.state 0 = Pair.initial B) :
    Prior v n ↔ InteriorSources v n := by
  constructor
  · intro writer i lt c w l x proposed above below
    obtain ⟨j,earlier,_,hit⟩ := writer i lt c w l x proposed above below
    exact (commit_iff cold).mpr (.inr ⟨j,earlier,hit⟩)
  intro seen i lt c w l x proposed above below
  obtain ⟨j,put,eq⟩ := seen i lt c w l x proposed above below
  cases j with
  | zero =>
    have z : w.value ((v.channel c).cut 0) = x := eq
    rw [Run.cut,Native.coldChannel v cold c,Q1.Progress.Evening.Interval.zero] at z
    exact False.elim (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) above) z)
  | succ j =>
    obtain ⟨earlier,rise,hit⟩ := (version_iff cold).mp ⟨put,eq⟩
    refine ⟨j,earlier,?_,hit⟩
    apply Classical.byContradiction
    intro away
    have unchanged : w.value ((v.channel c).cut (j+1)) = w.value ((v.channel c).cut j) :=
      congrArg (fun t : World => w.value (t.cut (B.slice c))) (Pair.isolated (v.step j) c away)
    exact Nat.ne_of_lt rise (unchanged.symm.trans hit.after)

theorem p7_iff_prior (cold : v.state 0 = Pair.initial B) :
    (∀ i c w l x j, ¬ Jumped v i c w l x j) ↔ ∀ n, Prior v n :=
  (p7_iff_interior cold).trans (forall_congr' fun _ => (prior_iff cold).symm)

#assert_proof_axioms Commit.after
#assert_proof_axioms strict
#assert_proof_axioms version_iff
#assert_proof_axioms commit_iff
#assert_proof_axioms prior_iff
#assert_proof_axioms p7_iff_prior
#print axioms p7_iff_prior
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Writes
