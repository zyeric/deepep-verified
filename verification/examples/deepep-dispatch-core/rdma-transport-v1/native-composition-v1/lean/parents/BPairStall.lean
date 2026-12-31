import BCadence

/-! A single failing channel, with real service and termination on the
other one. The actual scheduler alternates forever. -/
namespace Q1.Progress.Native.Joint
open Extra (JointRetry)
variable {B : Launch} {c : D} {u : Run (B.slice c)}

def withPeer (B : Launch) (c : D) (u : Run (B.slice c)) : LocalRuns B :=
  fun d => if h : d = c then h.symm ▸ u else single (B.slice d) []

theorem withSelf (B : Launch) (c : D) (u : Run (B.slice c)) : withPeer B c u c = u := by
  simp [withPeer]

theorem withOther (u : Run (B.slice c)) {d} (ne : d ≠ c) :
    withPeer B c u d = single (B.slice d) [] := by
  simp [withPeer,ne]

theorem starts (init : u.state 0 = World.initial (B.slice c)) : Started (withPeer B c u) := by
  intro d
  by_cases h : d = c
  · subst d; rw [withSelf]; exact init
  · rw [withOther _ h]; rfl

theorem exactCycles (a : Input) : JointRetry (single a []) 18 := by
  intro i
  refine ⟨i,Nat.le_refl _,by omega,rfl,fun _ => rfl,?_⟩
  funext wd l
  exact World.latestLane _ _ _ _ _ rfl

structure Isolated (B : Launch) (c : D) (u : Run (B.slice c)) (v : Pair.Trace B) : Prop where
  origin : Extra.Shared u
  start : v.state 0 = Pair.initial B
  cadence : Cadence v
  same : Alternates c (v.channel c) u
  base : ∀ e, Extra.Window.Base (v.channel e)
  retry : ∀ e, JointRetry (v.channel e) 36
  safe : ∀ i, AtTime v i
  never : ∀ i, ¬ Complete (B.slice c) ((v.channel c).cut i)
  stuck : ∀ i, ¬ v.Finished i
  missing : ¬ (v.channel c).Visible
  peer : ∀ e, e ≠ c → (v.channel e).Fair ∧
    Eventually (fun i => Complete (B.slice e) ((v.channel e).cut i))
  resume : ∀ n, ∃ w, Cadence w ∧ (∀ i, n ≤ i → ∀ l, (w.offer i).offer.sample l = none) ∧
    Continuation B (tape v.offer n) (v.state n) w ∧
    ∀ j, j ≤ n → tape w.offer j = tape v.offer j ∧ w.state j = v.state j

theorem isolate (h : Extra.Shared u) : Isolated B c u (interleave (withPeer B c u)) := by
  let runs := withPeer B c u
  let v := interleave runs
  have cold : Started runs := starts h.init
  have self : Alternates c (v.channel c) u := by
    have eq := alternating cold c
    unfold runs at eq
    rwa [withSelf] at eq
  have base : Extra.Window.Base (v.channel c) :=
    self.base ⟨h.workers,h.scalar,h.transport,h.copies⟩
  have other (e : D) (ne : e ≠ c) :
      Alternates e (v.channel e) (single (B.slice e) []) := by
    have eq := alternating cold e
    unfold runs at eq
    rwa [withOther _ ne] at eq
  have fair (e) (ne : e ≠ c) := (other e ne).fair.mpr (singleFair _ _)
  have stuck (i) : ¬ Complete (B.slice c) ((v.channel c).cut i) := by
    rw [Run.cut,self.clock]
    exact h.stuck _
  refine ⟨h,rfl,fun _ => rfl,self,?_,?_,safeAt v rfl,stuck,fun i f => stuck i (f.complete c),
    ?_,fun e ne => ⟨fair e ne,(fair e ne).terminates⟩,fun n => ⟨_,restartSafe runs n⟩⟩
  · intro e
    by_cases eq : e = c
    · subst e; exact base
    · exact (Extra.Window.ofOriginal (fair e eq)).toBase
  · intro e
    by_cases eq : e = c
    · subst e; exact self.retry h.joint
    · exact (other e eq).retry (exactCycles _)
  · intro loads
    have enough : (v.channel c).Fair := ⟨base.workers.scheduled,loads,base.transport,base.copies⟩
    obtain ⟨i,done⟩ := enough.terminates
    exact stuck i (done _ (Nat.le_refl _))

#assert_proof_axioms withSelf
#assert_proof_axioms withOther
#assert_proof_axioms starts
#assert_proof_axioms exactCycles
#assert_proof_axioms isolate
end Q1.Progress.Native.Joint
