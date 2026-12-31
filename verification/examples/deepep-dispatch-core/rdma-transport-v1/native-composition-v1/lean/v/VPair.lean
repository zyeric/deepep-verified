import VMany
import VSingle
import BPair

/-! All selected domains over the original paired clock. Both channels
must be fair; no obligations are added to the unselected F2 projections. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
abbrev Mask := D → D → Bool
variable {l : Launch} {v w : Pair.Trace l} {m : Mode} {take : Mask} {n i k : Nat} {c d : D}

def PairTest (m : Mode) (v : Pair.Trace l) (take : Mask) (n : Nat) : Prop :=
  ∀ c d, take c d = true → Viable m (v.channel c) d n

instance (m) (v : Pair.Trace l) (take n) : Decidable (PairTest m v take n) := by
  unfold PairTest
  infer_instance

def dispatch (c : D) (xs : List Attempt) : List Choice := xs.map fun o => ⟨c,o⟩

def pairCode (m : Mode) (take : Mask) (x : Pair.State) : List Choice :=
  dispatch 0 (channelCode m (take 0) (x 0)) ++ dispatch 1 (channelCode m (take 1) (x 1))

theorem pairBound (m take x) : (pairCode m take x).length ≤ 60 := by
  simp only [pairCode,dispatch,List.length_append,List.length_map]
  exact Nat.add_le_add (channelBound _ _ _) (channelBound _ _ _)

def PairedSame (v w : Pair.Trace l) (n : Nat) :=
  v.state 0 = w.state 0 ∧ ∀ i, i < n → v.offer i = w.offer i

theorem PairedSame.channel (s : PairedSame v w n) (c) : Same (v.channel c) (w.channel c) n :=
  ⟨congrFun s.1 c,fun i hi => congrArg (fun x : Choice => x.atChannel c) (s.2 i hi)⟩

theorem dispatchAt {xs : List Attempt} (hit : At v.offer n (dispatch c xs)) :
    At (v.channel c).offer n xs := by
  intro j hj
  change (v.offer (n+j)).atChannel c = _
  rw [hit j (by simp [dispatch,hj])]
  simp [dispatch,Choice.atChannel]

theorem dispatchAway {xs : List Attempt} (hit : At v.offer n (dispatch c xs)) {e : D}
    (off : e ≠ c) : v.state (n+xs.length) e = v.state n e ∧
      ∀ i, n ≤ i → i < n+xs.length → Interior (v.channel e) i ∧ Now (v.channel e) i := by
  have all : ∀ i, n ≤ i → i < n+xs.length → (v.offer i).channel = c := by
    intro i lo hi
    have eq := hit (i-n) (by simp [dispatch]; omega)
    rw [Nat.add_sub_of_le lo] at eq
    rw [eq]
    simp [dispatch]
  constructor
  · suffices aux : ∀ j, n ≤ j → j ≤ n+xs.length → v.state j e = v.state n e from
      aux _ (by omega) (Nat.le_refl _)
    intro j lo
    induction lo with
    | refl => exact fun _ => rfl
    | @step i hi ih =>
      intro h
      have ne : (v.offer i).channel ≠ e := fun f => off (f.symm.trans (all i hi h))
      exact (Pair.isolated (v.step i) e ne).trans (ih (by omega))
  · intro i lo hi
    have idle : (v.channel e).offer i = fresh .idle := by
      change (v.offer i).atChannel e = _
      simp [Choice.atChannel,all i lo hi,Ne.symm off]
    refine ⟨?_,nowAt idle⟩
    intro d site
    rw [Run.site,idle] at site
    contradiction

theorem pairWorks (init : v.state 0 = Pair.initial l) (ok : PairTest m v take n)
    (hit : At v.offer n (pairCode m take (v.state n))) :
    ∀ e, Interval m (v.channel e) (take e) n (pairCode m take (v.state n)).length := by
  let xs := channelCode m (take 0) (v.state n 0)
  let ys := channelCode m (take 1) (v.state n 1)
  change At v.offer n (dispatch 0 xs ++ dispatch 1 ys) at hit
  obtain ⟨h0,h1⟩ := hit.append
  rw [show (dispatch 0 xs).length = xs.length from by simp [dispatch]] at h1
  obtain ⟨leftSame,leftIdle⟩ := dispatchAway h1 (by decide : (0 : D) ≠ 1)
  obtain ⟨rightSame,rightIdle⟩ := dispatchAway h0 (by decide : (1 : D) ≠ 0)
  have left : Interval m (v.channel 0) (take 0) n xs.length :=
    channelWorks (congrFun init 0) (fun d h => (ok 0 d h).2) (dispatchAt h0)
  have right : Interval m (v.channel 1) (take 1) (n+xs.length) ys.length := by
    have eq : ys = channelCode m (take 1) ((v.channel 1).state (n+xs.length)) :=
      congrArg (channelCode m (take 1)) rightSame.symm
    have avail : ∀ d, take 1 d = true → Prepared m ((v.channel 1).state (n+xs.length)) d := by
      intro d yes
      change Prepared m (v.state (n+xs.length) 1) d
      rw [rightSame]
      exact (ok 1 d yes).2
    have at1 := dispatchAt h1
    rw [eq] at at1 ⊢
    exact channelWorks (congrFun init 1) avail at1
  have size : (pairCode m take (v.state n)).length = xs.length + ys.length := by
    simp [pairCode,dispatch,xs,ys]
  rw [size]
  intro e
  rcases two e with rfl | rfl
  · constructor
    · intro d yes
      change Aligned ((v.state (n+(xs.length+ys.length)) 0).scan d)
      rw [←Nat.add_assoc,leftSame]
      exact left.aligned d yes
    · intro i lo hi
      by_cases early : i < n+xs.length
      · exact left.steps i lo early
      obtain ⟨inside,now⟩ := leftIdle i (by omega) (by omega)
      exact ⟨inside,.inl now⟩
  · constructor
    · intro d yes
      rw [←Nat.add_assoc]
      exact right.aligned d yes
    · intro i lo hi
      by_cases early : i < n+xs.length
      · obtain ⟨inside,now⟩ := rightIdle i lo early
        exact ⟨inside,.inl now⟩
      exact right.steps i (by omega) (by omega)

#assert_proof_axioms pairWorks
#assert_proof_axioms pairBound
end Q1.Progress.Viability
