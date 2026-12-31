import VPair

/-! A single fair paired run, preserving the entire Choice tape.
The finite mask ranges over the original channel/destination pairs. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {l : Launch} {v w : Pair.Trace l} {m : Mode} {take : Mask} {n i k : Nat} {c d : D}

def nextPair (m : Mode) (v : Pair.Trace l) (take : Mask) (n : Nat) :=
  Native.extend l (Native.tape v.offer n ++ pairCode m take (v.state n))

structure JointSuccess (m : Mode) (v w : Pair.Trace l) (take : Mask) (n : Nat) : Prop where
  same : PairedSame v w n
  policy : ∀ c i, n ≤ i → Policy m (w.channel c) i
  fair : w.Fair
  done : Eventually (fun j => n < j ∧ w.Finished j ∧ ∀ c, HistorySafe (w.channel c) j)
  tracks : ∀ c d, take c d = true →
    Nonempty (Stream (w.channel c) c d) ∧ Preserves (v.channel c) (w.channel c) c d n

theorem currentPair (l : Launch) (p : List Choice) (c) :
    FreshAfter ((Native.extend l p).channel c) p.length := by
  intro i le
  have atI : ((Native.extend l p).channel c).offer i = (Pair.choose l i).atChannel c :=
    congrArg (fun k : Choice => k.atChannel c) (Native.past p (Pair.choose l) le)
  rw [Run.values,atI]
  unfold Choice.atChannel
  split <;> exact World.latestValues _ _ _

theorem jointConstruct (init : v.state 0 = Pair.initial l) (h : PairTest m v take n) :
    let z := nextPair m v take n
    let k := (pairCode m take (v.state n)).length
    JointSuccess m v z take n ∧ k ≤ 60 ∧ ∀ c, FreshAfter (z.channel c) (n+k) := by
  intro z k
  let p := pairCode m take (v.state n)
  have cold : z.state 0 = Pair.initial l := rfl
  obtain ⟨eq,calls⟩ := retainedAt (n := n) v.offer z.offer p (Pair.choose l) rfl
  have same : PairedSame v z n := ⟨init,eq⟩
  have ok : PairTest m z take n := fun c d yes =>
    (sameTest (congrFun init c) (same.channel c) m d).mp (h c d yes)
  have now (c) : FreshAfter (z.channel c) (n+k) := by
    have late := currentPair l (Native.tape v.offer n ++ p) c
    rw [List.length_append,Native.tape_length] at late
    exact late
  have all : ∀ c, Interval m (z.channel c) (take c) n k := by
    have state : v.state n = z.state n := funext fun c => (same.channel c).state (Nat.le_refl _)
    have equal : p = pairCode m take (z.state n) := congrArg (pairCode m take) state
    change ∀ c, Interval m (z.channel c) (take c) n p.length
    rw [equal] at calls ⊢
    exact pairWorks cold ok calls
  have fair : z.Fair := Native.extendFair _ _
  refine ⟨⟨same,fun c => policyAfter (congrFun cold c)
    (fun i lo hi => ((all c).steps i lo hi).2) (now c),fair,?_,?_⟩,pairBound _ _ _,now⟩
  · obtain ⟨j,finish⟩ := Native.sustained z cold fair
    exact ⟨max (n+1) j,fun t ht => ⟨by omega,finish t (by omega),
      fun c => safe _ (congrFun cold c) t⟩⟩
  · intro c d yes
    have steps := splice (congrFun cold c) (ok c d yes).1 (Nat.le_add_right n k)
      (all c).steps ((all c).aligned d yes) (now c)
    exact ⟨(streamIff _ (congrFun cold c) c d).mpr steps,anchored (same.channel c) steps⟩

theorem joint_iff (init : v.state 0 = Pair.initial l) (m take n) :
    PairTest m v take n ↔ ∃ w, JointSuccess m v w take n := by
  constructor
  · exact fun h => ⟨_,(jointConstruct init h).1⟩
  rintro ⟨w,ok⟩ c d yes
  obtain ⟨j,done⟩ := ok.done
  obtain ⟨lt,complete,_⟩ := done j (Nat.le_refl _)
  obtain ⟨s⟩ := (ok.tracks c d yes).1
  have current : m = .fresh → FreshAfter (w.channel c) n := by
    rintro rfl
    exact ok.policy c
  exact necessary (congrFun init c) (ok.same.channel c) current
    (Nat.le_of_lt lt) (complete.complete c) (s.point j).paired.reads

/-- One selected projection on a global trace requires nothing of
the other three projected prefixes. All choices of the pair are retained. -/
theorem one_iff (init : v.state 0 = Pair.initial l) (m) (c d : D) (n) :
    Viable m (v.channel c) d n ↔
      ∃ w, JointSuccess m v w (fun k e => decide (k = c ∧ e = d)) n := by
  rw [←joint_iff init]
  simp [PairTest]

/-- Exactness of a specified fair run still needs its actual reads. -/
theorem fixed (init : v.state 0 = Pair.initial l) (fair : v.Fair) (take : Mask) :
    Eventually v.Finished ∧
    ((∀ c d, take c d = true → Nonempty (Stream (v.channel c) c d)) ↔
      ∀ c d, take c d = true → ∀ i, ReadAt (v.channel c) d i) :=
  ⟨Native.sustained v init fair,
   ⟨fun h c d yes => (streamIff _ (congrFun init c) c d).mp (h c d yes),
    fun h c d yes => (streamIff _ (congrFun init c) c d).mpr (h c d yes)⟩⟩

#assert_proof_axioms jointConstruct
#assert_proof_axioms joint_iff
#assert_proof_axioms one_iff
#assert_proof_axioms fixed
#print axioms joint_iff
end Q1.Progress.Viability
