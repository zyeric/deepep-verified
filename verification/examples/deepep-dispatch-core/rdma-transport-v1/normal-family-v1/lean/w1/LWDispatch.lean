import LWChoices

/-! Entry point for the strengthened, finite-input, fixed-topology model.
A raw Choice list has its own executable admission criterion. This is a
claim about *some* continuation. The separate fixed-trace theorem
requires service and eventual visibility on that very trace. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 32768
set_option maxHeartbeats 5600000
variable {B : Launch} (u : DLayout.SharedInput B)
    (fit : ∀ d, Output.Evening.Fits B d) {v : Pair.Trace B}

/-- The completion and the provider are both derived on v. -/
theorem specified (cold : v.state 0 = Pair.initial B) (fair : v.Fair)
    (legal : ReadsLegal v) : CompleteRun u fit v := by
  obtain ⟨n,done⟩ := v.actualFinish cold fair
  have p := (prefixes_iff cold).mp legal n
  have history := (viable_iff cold done.complete).mpr p.histories
  exact enrich (Entrance.fromHistory u fit cold done p.words history)

theorem iffSpecified (cold : v.state 0 = Pair.initial B) :
    (v.Fair ∧ ReadsLegal v) ↔ CompleteRun u fit v :=
  ⟨fun ok => specified u fit cold ok.1 ok.2,fun ok => (necessary ok).2⟩

theorem iffRaw (cold : v.state 0 = Pair.initial B) :
    (RetryService v ∧ SettledSamples v ∧ ReadsLegal v) ↔ CompleteRun u fit v := by
  rw [← iffSpecified u fit cold,rawFair_iff,and_assoc]

theorem failure (cold : v.state 0 = Pair.initial B) :
    ¬ CompleteRun u fit v ↔ ReadFailure v ∨ (ReadsLegal v ∧ Starvation v) ∨
      (ReadsLegal v ∧ RetryService v ∧ StaleForever v) := by
  rw [← iffSpecified u fit cold,dispatch_iff u fit cold]
  exact diagnosis u fit cold

/-- Preserves every raw sample, disabled offer and retry. An admitted
tape need not be finished, and its actual future need not be fair. -/
theorem continuation (p : List Choice) :
    (Q1.Progress.Evening.Monitor.AllWords.run B p).strict = none ↔
    ∃ w : Pair.Trace B, Native.tape w.offer p.length = p ∧ CompleteRun u fit w := by
  constructor
  · intro ok
    let seed := Native.extend B p
    have init : seed.state 0 = Pair.initial B := rfl
    have same : Native.tape seed.offer p.length = p := Native.kept p (Pair.choose B)
    have test : Q1.Progress.Evening.Full seed p.length := by
      apply (Q1.Progress.Evening.Monitor.AllWords.full_pass init _).mp
      rw [Q1.Progress.Evening.Monitor.AllWords.atTime,same]
      exact ok
    obtain ⟨w,carried,k,stable⟩ := Q1.Progress.Evening.nextDelivery init test
    obtain ⟨_,actual⟩ := stable k (Nat.le_refl _)
    refine ⟨w,?_,enrich (Entrance.fromPrefix u fit actual.provider actual.done)⟩
    apply Eq.trans _ same
    unfold Native.tape
    apply List.map_congr_left
    intro i hi
    exact (carried.kept.same.2 i (List.mem_range.mp hi)).symm
  · rintro ⟨w,tape,valid⟩
    obtain ⟨init,_,legal⟩ := necessary valid
    have pass := (Q1.Progress.Evening.Monitor.AllWords.provider_iff init p.length).mpr
      ((prefixes_iff init).mp legal _)
    rw [Q1.Progress.Evening.Monitor.AllWords.atTime,tape] at pass
    exact pass

structure StreamResult (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (f : Nat → Choice) : Prop where
  only : ∀ y : Pair.Trace B, y = play B f ↔ y.state 0 = Pair.initial B ∧ y.offer = f
  offers : (play B f).offer = f
  exact : RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
    CompleteRun u fit (play B f)
  finite : Accepted B f ↔ ∀ i, ∃ y : Pair.Trace B,
    Native.tape y.offer i = Native.tape f i ∧ CompleteRun u fit y
  firstFault : ∀ n i, (Q1.Progress.Evening.Monitor.AllWords.run B (Native.tape f n)).strict = some i ↔
    i < n ∧ Provider (play B f) i ∧ Fault (play B f) i

theorem stream (f : Nat → Choice) : StreamResult u fit f := by
  refine ⟨fun _ => uniqueStream f,rfl,?_,?_,fun _ _ => alarm f⟩
  · have test : Accepted B f ↔ ReadsLegal (play B f) := accepted_iff (v := play B f) rfl
    rw [test]
    exact iffRaw u fit rfl
  · unfold Accepted
    apply forall_congr'
    intro i
    have h := continuation u fit (Native.tape f i)
    have size : (Native.tape f i).length = i := by simp [Native.tape]
    rw [size] at h
    exact h

/-- Control, matching output and the same-graph readback contract.
There is no provider, completion, schedule, host answer or Joint in
the inputs of this theorem. -/
structure DispatchContract (u : DLayout.SharedInput B)
    (fit : ∀ d, Output.Evening.Fits B d) : Prop where
  plans : Within B ↔ HasPlans u
  sizes : ∀ d, PacketCount.arrivals B d ≤ 357913936
  upstream : ∀ c d r s, -(2^31 : Int) < (B.words c d r s).rdmaEnd ∧
    (B.words c d r s).rdmaEnd ≤ (B.words c d r s).rdmaStart ∧
    (B.words c d r s).rdmaStart < 0 ∧
    N9.ForwarderBatch.decodePrefix (B.words c d r s).rdmaEnd =
      N9.ForwarderBatch.decodePrefix (B.words c d r s).rdmaStart + (B.slice c).total d s
  constructed : CompleteRun u fit (Native.Joint.Execute.actual B)
  streams : ∀ f : Nat → Choice, StreamResult u fit f
  existsRun : ∃ w : Pair.Trace B, w.state 0 = Pair.initial B ∧ w.Fair ∧
    ReadsLegal w ∧ CompleteRun u fit w
  specified : ∀ w : Pair.Trace B, w.state 0 = Pair.initial B →
    (w.Fair ∧ ReadsLegal w ↔ CompleteRun u fit w)
  raw : ∀ w : Pair.Trace B, w.state 0 = Pair.initial B →
    (RetryService w ∧ SettledSamples w ∧ ReadsLegal w ↔ CompleteRun u fit w)
  finite : ∀ p : List Choice,
    (Q1.Progress.Evening.Monitor.AllWords.run B p).strict = none ↔
      ∃ w : Pair.Trace B, Native.tape w.offer p.length = p ∧ CompleteRun u fit w
  failures : ∀ w : Pair.Trace B, w.state 0 = Pair.initial B →
    (¬ CompleteRun u fit w ↔ ReadFailure w ∨ (ReadsLegal w ∧ Starvation w) ∨
      (ReadsLegal w ∧ RetryService w ∧ StaleForever w))
  observed : ∀ {w : Pair.Trace B} {k : Nat} {p : Provider w k} {fin : w.Finished k},
    ∀ q : Supplied u fit p fin, OutputAt q
  agree : ∀ {v₁ v₂ : Pair.Trace B} {k l : Nat} {p : Provider v₁ k} {p' : Provider v₂ l}
    {a : v₁.Finished k} {b : v₂.Finished l},
    ∀ (q : Supplied u fit p a) (z : Supplied u fit p' b), SameInput q z

theorem dispatch (size : Within B) : DispatchContract u size.fits := by
  have main := enrich (Entrance.runOnce u size.fits)
  obtain ⟨init,fair,legal⟩ := necessary main
  exact ⟨plans_iff u,PacketCount.bound size,size.rdma,main,stream u size.fits,⟨_,init,fair,legal,main⟩,fun _ => iffSpecified u size.fits,
    fun _ => iffRaw u size.fits,continuation u size.fits,fun _ => failure u size.fits,
    fun q => output q,fun q z => sameInput q z⟩

theorem domain : Within B ↔ ∃ limits, DispatchContract u limits :=
  ⟨fun h => ⟨h.fits,dispatch u h⟩,fun ⟨limits,_⟩ => (within_iff B).mpr limits⟩

theorem masks :
    (∀ d r, hits B d r 0 + hits B d r 1 ≤ 44739242) ↔
    HasPlans u ∧ ∃ limits, DispatchContract u limits :=
  ⟨fun h => ⟨(plans_iff u).mp ((within_masks B).mpr h),
    (domain u).mp ((within_masks B).mpr h)⟩,
    fun h => (within_masks B).mp ((plans_iff u).mpr h.1)⟩

#assert_proof_axioms stream
#assert_proof_axioms masks
#assert_proof_axioms specified
#assert_proof_axioms iffSpecified
#assert_proof_axioms iffRaw
#assert_proof_axioms failure
#assert_proof_axioms continuation
#assert_proof_axioms dispatch
#assert_proof_axioms domain
#print axioms dispatch
end Q1.Progress.Output.Dispatch.Late
