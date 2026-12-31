import EALocal
import EARead
import VClasses

/-! A joint theorem for the particular trace and all previously chosen
F2 cuts. No current-value or all-word premise on the given execution. -/
namespace Q1.Progress.Evening
open CreditBridge CreditBridge.Lift Viability
open N9.CoordinatorWindow.Projected (activeLane)
variable {a : Input} {u : Run a} {l : Launch} {v w : Pair.Trace l} {d c : D} {i n : Nat}

abbrev every : Mask := fun _ _ => true
def Controlled (v : Pair.Trace l) := ∀ i, Guard v i
def Streams (v : Pair.Trace l) := ∀ c d, Nonempty (Stream (v.channel c) c d)

theorem of_history (h : Historical u i) (d : D) : Endpoints u d i := by
  constructor
  · intro s w req
    exact h _ _ (sampled u d s w req).2.1
  · intro s r ask
    have eq : raw u d s r i = u.values i (.report d r s) (activeLane s) :=
      Nat.min_eq_left (valueBound u i _ _)
    rw [eq]
    exact h _ _ ask

theorem backed_iff (v : Pair.Trace l) (n) :
    Backed v n ↔ ∀ c i, i < n → Historical (v.channel c) i := Iff.rfl

theorem before (h : Controlled v) (n) : Reach v n := fun i _ => h i

theorem transfer (init : v.state 0 = Pair.initial l) (same : PairedSame v w n) :
    Reach v n ↔ Reach w n := by
  rw [reach_iff init,reach_iff (same.1.symm.trans init)]
  exact ⟨fun h c d yes => (sameTest (congrFun init c) (same.channel c) _ d).mp (h c d yes),
    fun h c d yes => (sameTest (congrFun init c) (same.channel c) _ d).mpr (h c d yes)⟩

theorem streams (init : v.state 0 = Pair.initial l) (h : Controlled v) : Streams v :=
  fun c d => (streamIff _ (congrFun init c) c d).mpr (fun i => (h i c d).1)

theorem fixed_iff (init : v.state 0 = Pair.initial l) (fair : v.Fair) :
    Controlled v ↔ Streams v := by
  refine ⟨streams init,?_⟩
  intro paths i c d
  have ok := (allCutsExact (congrFun init c) (fair c) c d).mpr (paths c d) (i+1)
  exact ((succ_iff (congrFun init c) d i).mp ok).2

/-- No fairness, service, or later replay premise is needed to rule
out a rejected prefix, even if just one exact completion is proposed. -/
theorem needed (init : v.state 0 = Pair.initial l) (same : PairedSame v w n)
    (le : n ≤ i) (done : ∀ c, Complete (l.slice c) ((w.channel c).cut i))
    (ok : ∀ c d, Exact (w.channel c) c d i) : Reach v n := by
  apply (reach_iff init n).mpr
  intro c d _
  obtain ⟨_,_,path⟩ := ok c d
  exact necessary (congrFun init c) (same.channel c) (by intro bad; contradiction)
    le (done c) path.reads

structure Result (v w : Pair.Trace l) (n : Nat) : Prop where
  kept : Retained v w n
  allowed : Controlled w
  fair : w.Fair
  contract : Native.Joint.Contract w
  finish : Eventually (Native.Joint.CompleteHistory w)
  charts : Nonempty (Charts v every n)
  exact : Matched v w every n

theorem result (init : v.state 0 = Pair.initial l) (same : PairedSame v w n)
    (controlled : Controlled w) (fair : w.Fair) : Result v w n := by
  have cold := same.1.symm.trans init
  obtain ⟨contract,done⟩ := (Native.Joint.combined w cold).2.2 fair
  have prefixOK := (transfer init same).mpr (before controlled n)
  refine ⟨same.retained,controlled,fair,contract,done,charts init prefixOK,?_⟩
  intro p
  let pick c d (h : every c d = true) :=
    anchored (c := c) (same.channel c) (fun i => (controlled i c d).1) (p c d h)
  let f c d h := (pick c d h).choose
  have kept c d h := (pick c d h).choose_spec
  refine ⟨f,kept,?_⟩
  obtain ⟨t,late⟩ := done
  refine ⟨max t (n+1),fun i hi => ⟨by omega,late i (by omega),?_⟩⟩
  intro c d h
  have stop := kept c d h n (Nat.le_refl n)
  obtain ⟨xs,eq,seg⟩ := (f c d h).later (i := n) (n := i) (by omega)
  change ((f c d h).point n).atCut = (p c d h).last.atCut ∧
    ((f c d h).point n).frames = (p c d h).last.frames at stop
  rw [stop.1] at seg
  rw [stop.2] at eq
  exact ⟨xs,by rw [←eq]; exact ((f c d h).point i).paired,seg⟩

theorem specified (init : v.state 0 = Pair.initial l) (h : Controlled v) (fair : v.Fair)
    (n : Nat) : Result v v n :=
  result init ⟨rfl,fun _ _ => rfl⟩ h fair

theorem Result.progress (r : Result v w n) (c : D)
    (unfinished : ¬ Complete (l.slice c) ((v.channel c).cut n)) :
    ∃ i, n ≤ i ∧ Reach w (i+1) ∧
      (∀ j, n ≤ j → j ≤ i → (w.channel c).cut j = (v.channel c).cut n) ∧
      Native.Joint.Advance w c i := by
  have eq : (v.channel c).cut n = (w.channel c).cut n :=
    congrArg (fun x : World => x.cut (l.slice c)) ((r.kept.same.channel c).state (Nat.le_refl n))
  rw [eq] at unfinished ⊢
  obtain ⟨i,le,flat,step⟩ := r.contract.change c n unfinished
  exact ⟨i,le,before r.allowed _,flat,step⟩

/-- The largest prefix language preserving an exact fair continuation.
Forward direction also supplies the stronger all-word history suffix.
Backward direction allows arbitrary native interval samples. -/
theorem maximal (init : v.state 0 = Pair.initial l) (n) :
    Reach v n ↔ ∃ w, PairedSame v w n ∧ w.Fair ∧ Streams w := by
  constructor
  · intro ok
    have q := (jointConstruct init ((reach_iff init n).mp ok)).1
    exact ⟨_,q.same,q.fair,fun c d => (q.tracks c d rfl).1⟩
  · rintro ⟨w,same,fair,paths⟩
    exact (transfer init same).mpr
      (before ((fixed_iff (same.1.symm.trans init) fair).mpr paths) n)

theorem extend (init : v.state 0 = Pair.initial l) (ok : Reach v n) :
    ∃ w, Result v w n ∧ ∀ c i, n ≤ i → Historical (w.channel c) i := by
  have q := (jointConstruct init ((reach_iff init n).mp ok)).1
  have safe := (fixed_iff (q.same.1.symm.trans init) q.fair).mpr (fun c d => (q.tracks c d rfl).1)
  exact ⟨_,result init q.same safe q.fair,q.policy⟩

#assert_proof_axioms fixed_iff
#assert_proof_axioms needed
#assert_proof_axioms specified
#assert_proof_axioms Result.progress
#assert_proof_axioms maximal
#assert_proof_axioms extend
end Q1.Progress.Evening
