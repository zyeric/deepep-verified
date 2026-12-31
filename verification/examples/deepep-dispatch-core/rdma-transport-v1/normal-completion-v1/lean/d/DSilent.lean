import DFinish

/-! Close an end-to-end prefix without replacing an arbitrary suffix.
A completed cut issues *no* word request on any site or lane. This is
stronger than the three control tests used in DFinite alone. -/
namespace Q1.Progress.Output.Dispatch.Closed
open CreditBridge.Lift
open Q1.Progress.Evening (Backed Provider Full)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

theorem stopped {a : Input} {x : World} (ok : x.Sound a) (done : Complete a (x.cut a))
    (l : L) (s : Site) : x.asks a l s = none := by
  cases s with
  | start src t =>
    simp only [World.asks]
    apply ite_eq_right
    rintro ⟨_,member,unpacked,_⟩
    have valid := ((a.mem _ src t).mp member).1
    have packed := (of_decide_eq_true (show (x.tx src).joined a src = true from done.joined src)
      t (List.mem_range.mpr valid)).1
    exact Bool.false_ne_true (unpacked.symm.trans packed)
  | submit d src =>
    have full : (x.wire d src).sent = a.total d src := (done.links d src).2.1
    simp [World.asks,full]
  | run d r =>
    have phase := (N9.ForwarderBatch.reached_invariant (ok.endp d r).reached).retired.mp
      (done.retired d r)
    simp [World.asks,phase]
  | receive d r =>
    have full : (x.ports d r).done = a.rows d r := (done.windows d r).2.1
    simp [World.asks,full]
  | scan d =>
    have ended : (x.scan d).exited = true := done.exited d
    simp [World.asks,ended]
  | _ => rfl

variable {B : Launch} {v : Pair.Trace B} {n : Nat}

theorem backing (done : Done v n) (stored : Backed v n) (k : Nat) : Backed v k := by
  intro c i _ w l h
  by_cases inside : i < n
  · exact stored c i inside w l h
  let z := v.channel c
  have full : Complete (B.slice c) (z.cut i) := by
    rw [Run.cut,z.stays (done c) i (Nat.le_of_not_lt inside)]
    exact done c
  have quiet := stopped (z.sound i) full l (z.site i)
  have impossible : none = some w := quiet.symm.trans h
  contradiction

theorem every (ready : Provider v n) (done : Done v n) (k : Nat) : Full v k := by
  obtain ⟨tr⟩ := (finite_iff ready.cold done).mpr ready.histories
  exact (Q1.Progress.Evening.full_iff ready.cold k).mpr
    ⟨(Q1.Progress.Evening.maximal ready.cold k).mpr
      ⟨v,⟨rfl,fun _ _ => rfl⟩,terminalFair done,fun c d => ⟨tr c d⟩⟩,
      backing done ready.words k⟩

theorem criterion (cold : v.state 0 = Pair.initial B) (fair : v.Fair) :
    (∃ k, v.Finished k ∧ Full v k) ↔ ∀ k, Full v k := by
  constructor
  · rintro ⟨k,h,gate⟩
    exact every (Q1.Progress.Evening.provide cold gate) h.complete
  · intro h
    obtain ⟨k,finish⟩ := v.actualFinish cold fair
    exact ⟨k,finish,h k⟩

#assert_proof_axioms stopped
#assert_proof_axioms backing
#assert_proof_axioms every
#assert_proof_axioms criterion
#print axioms criterion
end Q1.Progress.Output.Dispatch.Closed
