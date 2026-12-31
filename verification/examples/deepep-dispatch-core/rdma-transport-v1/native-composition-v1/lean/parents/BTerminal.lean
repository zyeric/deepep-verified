import BContract

/-! The fairness predicates quantify over continuously pending work
and actual requests in this finite model. After completion there are
neither; a converse for arbitrary suffixes is therefore available. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {x : World} {u : Run a} {B : Launch} {v : Pair.Trace B}

theorem noWaiting (ok : x.Sound a) (done : Complete a (x.cut a)) (op : Site) :
    ¬ x.waiting a op := by
  cases op with
  | start s t =>
    rintro ⟨lt,empty,_⟩
    have joined : (x.tx s).joined a s = true := done.joined s
    have all := of_decide_eq_true joined t (List.mem_range.mpr lt)
    exact Bool.false_ne_true (empty.symm.trans all.1)
  | mark s t d =>
    rintro ⟨hit,_,off⟩
    have joined : (x.tx s).joined a s = true := done.joined s
    have all := of_decide_eq_true joined t (List.mem_range.mpr ((a.mem _ _ _).mp hit).1)
    exact off (all.2 d hit)
  | submit d s =>
    exact Nat.not_lt_of_ge (Nat.le_of_eq (done.links d s).2.1.symm)
  | deliver d s =>
    exact Nat.not_lt_of_ge (Nat.le_of_eq
      ((done.links d s).2.1.trans (done.links d s).2.2.1.symm))
  | apply d s => exact Nat.not_lt_of_ge (Nat.le_of_eq (done.links d s).2.2.2.1.symm)
  | scan d => exact fun active => Bool.false_ne_true (active.symm.trans (done.exited d))
  | run d r => exact fun active => Bool.false_ne_true (active.1.symm.trans (done.retired d r))
  | waitCopy d r =>
    have ended := (N9.ForwarderBatch.reached_invariant (ok.endp d r).reached).retired.mp
      (done.retired d r)
    simp [World.waiting,Forward.waiting,ended]
  | receive d r => exact fun active =>
      Nat.not_lt_of_ge (Nat.le_of_eq (done.windows d r).2.1.symm) active.2
  | finishRead d r =>
    intro wait
    obtain ⟨n,eq⟩ := Option.isSome_iff_exists.mp wait
    obtain ⟨lo,hi⟩ := (ok.endp d r).receipt n eq
    have endAt : (x.endp d r).window.tail = (x.endp d r).window.done :=
      (done.windows d r).1.trans (done.windows d r).2.1.symm
    omega
  | idle => exact id

theorem fairAfter {n : Nat} (done : Complete a (u.cut n)) : u.Fair := by
  have complete (i) (ge : n ≤ i) : Complete a (u.cut i) := by
    rw [Run.cut,u.stays done i ge]
    exact done
  have each (k) : u.FairKind k := by
    intro op _ i pending
    have h := Nat.le_max_left n i
    exact (noWaiting (u.sound _) (complete _ h) op (pending _ (Nat.le_max_right _ _))).elim
  refine ⟨each _,?_,each _,each _⟩
  intro wd l _
  refine ⟨n,fun i ge asks => ?_⟩
  rw [Extra.noRead (u.sound i) (complete i ge)] at asks
  contradiction

theorem fairIff (u : Run a) : u.Fair ↔ ∃ n, Complete a (u.cut n) := by
  constructor
  · intro fair
    obtain ⟨k,after⟩ := fair.terminates
    exact ⟨k,after k (Nat.le_refl _)⟩
  · rintro ⟨n,done⟩
    exact fairAfter done

theorem exactContract (cold : v.state 0 = Pair.initial B) :
    (v.Fair ↔ Contract v) ∧ (Contract v ↔ ∃ n, End v n) ∧
      ((∃ n, End v n) ↔ Eventually (End v)) := by
  have ok (x : Contract v) : ∃ n, End v n := by
    obtain ⟨n,done⟩ := x.finish
    exact ⟨_,done n (Nat.le_refl _)⟩
  have converse : (∃ n, End v n) → v.Fair := by
    rintro ⟨_,endAt⟩ c
    exact fairAfter (endAt.done.complete c)
  refine ⟨⟨contract v cold,fun h => converse (ok h)⟩,⟨ok,fun h => contract v cold (converse h)⟩,
    ⟨fun h => (contract v cold (converse h)).finish,?_⟩⟩
  rintro ⟨k,after⟩
  exact ⟨k,after _ (Nat.le_refl _)⟩

#assert_proof_axioms noWaiting
#assert_proof_axioms fairAfter
#assert_proof_axioms fairIff
#assert_proof_axioms exactContract
end Q1.Progress.Native.Joint
