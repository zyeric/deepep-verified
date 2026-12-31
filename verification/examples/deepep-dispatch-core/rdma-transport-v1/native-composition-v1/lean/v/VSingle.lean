import VSteps
import VAnchor

/-! Single native run. The witness is computed from the prefix. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u v : Run a} {m : Mode} {d c : D} {n i j : Nat} {t : P} {fs : List Global}

theorem retainedAt {E : Type} (f g : Nat → E) (p : List E) (s : Nat → E)
    (chosen : g = Native.retain (Native.tape f n ++ p) s) :
    (∀ i, i < n → f i = g i) ∧ At g n p := by
  have held : At g 0 (Native.tape f n ++ p) := by
    intro i hi
    simp only [Nat.zero_add,chosen,Native.retain,dite_eq_left hi]
  obtain ⟨first,tail⟩ := held.append
  rw [Nat.zero_add,Native.tape_length] at tail
  refine ⟨?_,tail⟩
  intro i hi
  have eq := first i (by simp [hi])
  simpa [Native.tape] using eq.symm

def witness (m : Mode) (u : Run a) (d : D) (n : Nat) : Run a :=
  Native.single a (Native.tape u.offer n ++ repair m (u.state n) d)

structure Success (m : Mode) (u v : Run a) (d : D) (n : Nat) : Prop where
  same : Same u v n
  policy : ∀ i, n ≤ i → Policy m v i
  fair : v.Fair
  done : Eventually (fun j => n < j ∧ Complete a (v.cut j) ∧ HistorySafe v j)
  streams : ∀ c, Nonempty (Stream v c d) ∧ Preserves u v c d n

/-- Native future is chosen once, before quantifying over the exact F2 families.
Even the history witness has at most one non-current attempt after the cut. -/
theorem construct (init : u.state 0 = World.initial a) (h : Viable m u d n) :
    let z := witness m u d n
    let k := (repair m (u.state n) d).length
    Success m u z d n ∧ k ≤ 15 ∧ FreshAfter z (n+k) ∧
      ∀ i, n ≤ i → ¬ Now z i → i+1 = n+k := by
  intro z k
  let p := repair m (u.state n) d
  have start : z.state 0 = World.initial a := rfl
  obtain ⟨equal,attempts⟩ := retainedAt (n := n) u.offer z.offer p (Native.roundChoice a) rfl
  have same : Same u z n := ⟨init,equal⟩
  have atCut := same.state (Nat.le_refl _)
  have aligned : FixedBlock m z d n k := by
    have kept : Prepared m (z.state n) d := atCut ▸ h.2
    have eq : p = repair m (z.state n) d := congrArg (fun x => repair m x d) atCut
    change FixedBlock m z d n p.length
    rw [eq] at attempts ⊢
    exact repairWorks (stopped start d n) kept attempts
  have now : FreshAfter z (n+k) := by
    intro i hi
    apply nowAt (k := (Native.roundChoice a i).site)
    have late : (Native.tape u.offer n ++ p).length ≤ i := by simpa [show k = p.length from rfl] using hi
    exact Native.past _ (Native.roundChoice a) late
  have each := splice (m := m) start (same.reads init h.1) (Nat.le_add_right n k)
    (fun i lo hi => ⟨(aligned.moves i lo hi).2.1,(aligned.moves i lo hi).2.2.1⟩)
    aligned.result now
  have fair : z.Fair := Native.singleFair _ _
  have pol := policyAfter (m := m) start (fun i lo hi => (aligned.moves i lo hi).2.2.1) now
  refine ⟨⟨same,pol,fair,?_,fun c =>
    ⟨(streamIff z start c d).mpr each,anchored same each⟩⟩,short _ _ _,now,?_⟩
  · obtain ⟨j,done⟩ := fair.terminates
    exact ⟨max j (n+1),fun i hi => ⟨by omega,done i (by omega),safe z start i⟩⟩
  · intro i lo stale
    have before : i < n+k := Nat.lt_of_not_ge (fun le => stale (now i le))
    have late : ¬ i+1 < n+k := fun e => stale ((aligned.moves i lo before).2.2.2 e)
    omega

def CanFinish (m : Mode) (u : Run a) (c d : D) (n : Nat) :=
  ∃ v : Run a, Same u v n ∧ (∀ i, n ≤ i → Policy m v i) ∧ v.Fair ∧
    Eventually (fun j => n < j ∧ Complete a (v.cut j)) ∧
    Nonempty (Stream v c d) ∧ Preserves u v c d n

/-- Only one completion index and an exact trace through it. In history
mode arbitrary native interval choices are admitted on the right. -/
def FinishesOnce (m : Mode) (u : Run a) (c d : D) (n : Nat) :=
  ∃ v : Run a, ∃ j, Same u v n ∧ n ≤ j ∧
    (m = .fresh → ∀ i, n ≤ i → i < j → Now v i) ∧
    Complete a (v.cut j) ∧ Exact v c d j

theorem Success.finish (h : Success m u v d n) (c) : CanFinish m u c d n := by
  obtain ⟨j,done⟩ := h.done
  exact ⟨v,h.same,h.policy,h.fair,⟨j,fun i hi => ⟨(done i hi).1,(done i hi).2.1⟩⟩,h.streams c⟩

theorem CanFinish.once (h : CanFinish m u c d n) : FinishesOnce m u c d n := by
  obtain ⟨v,same,pol,_,⟨j,late⟩,⟨series⟩,_⟩ := h
  obtain ⟨strict,done⟩ := late j (Nat.le_refl j)
  refine ⟨v,j,same,Nat.le_of_lt strict,?_,done,_,_,(series.point j).paired⟩
  rintro rfl i lo _
  exact pol i lo

theorem FinishesOnce.test (h : FinishesOnce m u c d n) (init : u.state 0 = World.initial a) :
    Viable m u d n := by
  obtain ⟨v,j,same,le,fresh,done,_,_,paired⟩ := h
  have start := same.1.symm.trans init
  exact (sameTest init same m d).mpr
    (backward start le fresh ⟨paired.reads,.inl (stopped start d j (done.exited d))⟩)

theorem viable_iff (init : u.state 0 = World.initial a) (m c d n) :
    Viable m u d n ↔ CanFinish m u c d n :=
  ⟨fun h => (construct init h).1.finish c,fun h => h.once.test init⟩

theorem finite_iff (init : u.state 0 = World.initial a) (m c d n) :
    Viable m u d n ↔ FinishesOnce m u c d n :=
  ⟨fun h => ((viable_iff init m c d n).mp h).once,fun h => h.test init⟩

theorem specified (path : Coupled u c d n t fs) (m : Mode) :
    Prepared m (u.state n) d ↔
    ∃ v : Run a, Same u v n ∧ v.Fair ∧ (∀ i, n ≤ i → Policy m v i) ∧
      ∃ s : Stream v c d, (s.point n).atCut = t ∧ (s.point n).frames = fs ∧
        Eventually (fun j => n < j ∧ Complete a (v.cut j) ∧
          ∃ xs, Coupled v c d j (s.point j).atCut (fs ++ xs) ∧
            Segment a c d t (s.point j).atCut xs) := by
  constructor
  · intro ready
    have ok := (construct path.init (m := m) ⟨path.reads,ready⟩).1
    obtain ⟨s,atN,frames,later⟩ := (ok.streams c).2.path path
    obtain ⟨j,done⟩ := ok.done
    refine ⟨_,ok.same,ok.fair,ok.policy,s,atN,frames,j,?_⟩
    intro i hi
    obtain ⟨lt,complete,_⟩ := done i hi
    exact ⟨lt,complete,later i (Nat.le_of_lt lt)⟩
  · rintro ⟨v,same,_,pol,s,_,_,j,done⟩
    obtain ⟨lt,complete,_⟩ := done j (Nat.le_refl j)
    have fresh : m = .fresh → FreshAfter v n := by
      rintro rfl
      exact pol
    exact (necessary path.init same fresh (Nat.le_of_lt lt) complete (s.point j).paired.reads).2

#assert_proof_axioms construct
#assert_proof_axioms viable_iff
#assert_proof_axioms finite_iff
#assert_proof_axioms specified
#print axioms viable_iff
end Q1.Progress.Viability
