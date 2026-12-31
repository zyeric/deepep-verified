import VGlobal
import BClient

/-! All selected finite families, on the same completed B clock.
No certificate of a future execution occurs on the input side. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {l : Launch} {v w : Pair.Trace l} {m : Mode} {take : Mask} {n : Nat}

structure Retained (v w : Pair.Trace l) (n : Nat) : Prop where
  same : PairedSame v w n
  tape : ∀ i, i ≤ n → Native.tape w.offer i = Native.tape v.offer i
  states : ∀ i, i ≤ n → w.state i = v.state i

theorem PairedSame.retained (h : PairedSame v w n) : Retained v w n := by
  refine ⟨h,?_,?_⟩
  · intro i hi
    apply List.map_congr_left
    exact fun j hj => (h.2 j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hi)).symm
  · exact fun i hi => funext fun c => ((h.channel c).state hi).symm

def Charts (v : Pair.Trace l) (take : Mask) (n : Nat) :=
  ∀ c d, take c d = true → Frozen (v.channel c) c d n

def Matched (v w : Pair.Trace l) (take : Mask) (n : Nat) :=
  ∀ p : Charts v take n, ∃ f : ∀ c d, take c d = true → Stream (w.channel c) c d,
    (∀ c d h i, (le : i ≤ n) →
      ((f c d h).point i).atCut = ((p c d h).point i le).atCut ∧
      ((f c d h).point i).frames = ((p c d h).point i le).frames) ∧
    Eventually (fun j => n < j ∧ Native.Joint.CompleteHistory w j ∧
      ∀ c d h, ∃ xs, Coupled (w.channel c) c d j ((f c d h).point j).atCut
        ((p c d h).last.frames ++ xs) ∧
        Segment (l.slice c) c d (p c d h).last.atCut ((f c d h).point j).atCut xs)

theorem JointSuccess.client (init : v.state 0 = Pair.initial l) (ok : JointSuccess m v w take n) :
    Retained v w n ∧ Native.Joint.Contract w ∧
      Eventually (Native.Joint.CompleteHistory w) ∧ Matched v w take n := by
  have cold := ok.same.1.symm.trans init
  obtain ⟨contract,done⟩ := (Native.Joint.combined w cold).2.2 ok.fair
  refine ⟨ok.same.retained,contract,done,?_⟩
  intro charts
  let witness c d h := (ok.tracks c d h).2 (charts c d h)
  let streams c d h := (witness c d h).choose
  have kept c d h := (witness c d h).choose_spec
  refine ⟨streams,kept,?_⟩
  obtain ⟨t,fromT⟩ := done
  refine ⟨max t (n+1),?_⟩
  intro j le
  have lt : n < j := by omega
  refine ⟨lt,fromT j (by omega),?_⟩
  intro c d yes
  have stop := kept c d yes n (Nat.le_refl _)
  obtain ⟨xs,eq,seg⟩ := (streams c d yes).later (Nat.le_of_lt lt)
  change ((streams c d yes).point n).atCut = (charts c d yes).last.atCut ∧
    ((streams c d yes).point n).frames = (charts c d yes).last.frames at stop
  rw [stop.1] at seg
  rw [stop.2] at eq
  exact ⟨xs,by rw [←eq]; exact ((streams c d yes).point j).paired,seg⟩

theorem jointClient (init : v.state 0 = Pair.initial l) (test : PairTest m v take n) :
    let z := nextPair m v take n
    Retained v z n ∧ JointSuccess m v z take n ∧ Native.Joint.Contract z ∧
      Eventually (Native.Joint.CompleteHistory z) ∧ Matched v z take n := by
  have ok := (jointConstruct init test).1
  have consume := ok.client init
  exact ⟨consume.1,ok,consume.2⟩

theorem chartsExist (init : v.state 0 = Pair.initial l) (test : PairTest m v take n) :
    Nonempty (Charts v take n) := by
  have existsAt c d (yes : take c d = true) : Nonempty (Frozen (v.channel c) c d n) := by
    obtain ⟨_,_,path⟩ := (iffReads (v.channel c) (congrFun init c) c d n).mpr (test c d yes).1
    obtain ⟨p,_⟩ := freeze path
    exact ⟨p⟩
  exact ⟨fun c d h => Classical.choice (existsAt c d h)⟩

/-- The common completion statement with externally supplied frame families.
Nonempty on the right prevents vacuity even for failed replays. -/
theorem charts_iff (init : v.state 0 = Pair.initial l) (m take n) :
    PairTest m v take n ↔ Nonempty (Charts v take n) ∧
      ∃ w, Retained v w n ∧ (∀ c i, n ≤ i → Policy m (w.channel c) i) ∧
        w.Fair ∧ Matched v w take n := by
  constructor
  · intro ok
    obtain ⟨kept,good,_,_,chart⟩ := jointClient init ok
    exact ⟨chartsExist init ok,_,kept,good.policy,good.fair,chart⟩
  rintro ⟨⟨p⟩,w,retained,pol,fair,charts⟩
  have cold := retained.same.1.symm.trans init
  obtain ⟨t,late⟩ := Native.sustained w cold fair
  obtain ⟨f,_⟩ := charts p
  intro c d yes
  have policy : m = .fresh → FreshAfter (w.channel c) n := by
    rintro rfl
    exact pol c
  exact necessary (congrFun init c) (retained.same.channel c) policy (Nat.le_max_left n t)
    ((late _ (Nat.le_max_right n t)).complete c) ((f c d yes).point _).paired.reads

#assert_proof_axioms PairedSame.retained
#assert_proof_axioms JointSuccess.client
#assert_proof_axioms jointClient
#assert_proof_axioms chartsExist
#assert_proof_axioms charts_iff
#print axioms jointClient
end Q1.Progress.Viability
