import LWScheduler

/-! Liveness on the supplied stream of raw Choices. Waiting commits the
scheduler to an attempt, which may fail. Visibility constrains effective
samples. Neither clause imposes a retry count or bounded response time. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (AtRead Provider)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {i j m n : Nat} {c : D} {w : Word} {l : L}

/-- Service of every continuously enabled site, including transports
and copy completions. Raw selection matters even for an idle projection. -/
def RetryService (v : Pair.Trace B) :=
  ∀ c k n, (∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) →
    ∃ i, n ≤ i ∧ (v.offer i).channel = c ∧ (v.offer i).offer.site = k

/-- In this finite bounded model the simultaneous threshold exists.
The threshold is per run, with no externally prescribed time bound. -/
def SettledSamples (v : Pair.Trace B) :=
  ∃ n, ∀ i, n ≤ i → ∀ c w l x, Proposed v i c w l x →
    clipped v i c w x = w.value ((v.channel c).cut i)

/-- One fixed channel and site are continuously waiting from n onward,
but every subsequent choice misses that channel or that site. -/
def Starvation (v : Pair.Trace B) :=
  ∃ c k n, (∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) ∧
    ∀ i, n ≤ i → (v.offer i).channel = c → (v.offer i).offer.site ≠ k

/-- A single channel, word and lane repeatedly read below the stable
limit, even if other retries on that channel sometimes succeed. -/
def StaleForever (v : Pair.Trace B) :=
  ∃ (c : D) (w : Word) (l : L) (a limit : Nat), (∀ i, a ≤ i → w.value ((v.channel c).cut i) = limit) ∧
    ∀ n, ∃ i x, n ≤ i ∧ a ≤ i ∧ Proposed v i c w l x ∧ clipped v i c w x < limit

theorem retryOfFair (fair : v.Fair) : RetryService v := by
  intro c k n wait
  obtain ⟨i,le,hit⟩ := (fair c).offered k n wait
  have here : (v.offer i).channel = c := by
    apply chooseBusy
    intro quiet
    have pending := wait i le
    rw [← hit,quiet] at pending
    exact pending
  rw [Run.site,chosenOffer here] at hit
  exact ⟨i,le,here,hit⟩

theorem RetryService.each (s : RetryService v) (c : D) (kind : Kind) :
    (v.channel c).FairKind kind := by
  intro k _ n wait
  obtain ⟨i,le,here,hit⟩ := s c k n wait
  exact ⟨i,le,(congrArg Attempt.site (chosenOffer here)).trans hit⟩

theorem retry_iff (v : Pair.Trace B) : RetryService v ↔ ¬ Starvation v := by
  constructor
  · rintro h ⟨c,k,n,wait,miss⟩
    obtain ⟨i,le,here,hit⟩ := h c k n wait
    exact miss i le here hit
  intro no c k n wait
  apply Classical.byContradiction
  intro lost
  exact no ⟨c,k,n,wait,fun i le here hit => lost ⟨i,le,here,hit⟩⟩

theorem explicitStale (ask : AtRead (v.channel c) i w l)
    (ne : (v.channel c).values i w l ≠ w.value ((v.channel c).cut i)) :
    ∃ x, Proposed v i c w l x ∧ clipped v i c w x < w.value ((v.channel c).cut i) := by
  have here := chooseRead (v := v) (c := c) ask
  cases raw : (v.offer i).offer.sample l with
  | none =>
    have empty : ((v.channel c).offer i).sample l = none := by rw [chosenOffer here,raw]
    exact False.elim (ne (World.latestLane _ _ _ _ _ empty))
  | some x =>
    rw [AtRead,Run.site,chosenOffer here] at ask
    have p : Proposed v i c w l x := ⟨here,raw,ask⟩
    refine ⟨x,p,?_⟩
    rw [← p.value]
    exact Nat.lt_of_le_of_ne (Q1.Progress.Evening.Interval.upper _ _ _ _) ne

theorem settledOfVisible (vis : ∀ c, (v.channel c).Visible) : SettledSamples v := by
  obtain ⟨n,tail⟩ := Eventually.fin
    (fun c i => (v.channel c).values i = current ((v.channel c).cut i))
    (fun c => (vis c).fresh)
  exact ⟨n,fun i le c w l _ p =>
    p.value.symm.trans (congrFun (congrFun (tail i le c) w) l)⟩

theorem SettledSamples.noStale (h : SettledSamples v) : ¬ StaleForever v := by
  obtain ⟨n,tail⟩ := h
  rintro ⟨c,w,l,a,_,fixed,late⟩
  obtain ⟨i,x,hi,ge,p,lt⟩ := late n
  exact Nat.ne_of_lt lt ((tail i hi c w l x p).trans (fixed i ge))

theorem visibleOfNoStale (no : ¬ StaleForever v) (c : D) : (v.channel c).Visible := by
  intro w l stable
  obtain ⟨a,fixed⟩ := stable
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨c,w,l,a,w.value ((v.channel c).cut a),fun i hi => fixed i a hi (Nat.le_refl _),?_⟩
  intro n
  apply Classical.byContradiction
  intro deny
  apply fail
  refine ⟨max n a,?_⟩
  intro i hi ask
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,p,lt⟩ := explicitStale (v := v) (c := c) (i := i) (l := l) (w := w) ask ne
  have ge : a ≤ i := by omega
  exact deny ⟨i,x,by omega,ge,p,
    Nat.lt_of_lt_of_le lt (Nat.le_of_eq (fixed i a ge (Nat.le_refl _)))⟩

theorem settled_iff (v : Pair.Trace B) : SettledSamples v ↔ ¬ StaleForever v :=
  ⟨SettledSamples.noStale,fun no => settledOfVisible (visibleOfNoStale no)⟩

theorem rawFair_iff (v : Pair.Trace B) : v.Fair ↔ RetryService v ∧ SettledSamples v :=
  ⟨fun fair => ⟨retryOfFair fair,settledOfVisible (fun c => (fair c).visible)⟩,
   fun h c => ⟨h.1.each c _,visibleOfNoStale h.2.noStale c,h.1.each c _,h.1.each c _⟩⟩

/-- A strict change between j and j+1 with every preceding projection
unchanged since i. The raw choices along that interval are retained. -/
def FirstChange {α : Type} (f : Nat → α) (i j : Nat) :=
  i ≤ j ∧ (∀ t, i ≤ t → t ≤ j → f t = f i) ∧ f (j+1) ≠ f j

theorem FirstChange.only {α : Type} {f : Nat → α} (u : FirstChange f i j)
    (v : FirstChange f i n) : j = n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun lt => v.2.2
      ((u.2.1 _ (Nat.le_succ_of_le v.1) lt).trans (u.2.1 _ v.1 (Nat.le_of_lt lt)).symm))
  · exact Nat.le_of_not_gt (fun lt => u.2.2
      ((v.2.1 _ (Nat.le_succ_of_le u.1) lt).trans (v.2.1 _ u.1 (Nat.le_of_lt lt)).symm))

theorem beforeFinish (done : v.Finished m) (move : Native.Joint.Advance v c i) : i < m := by
  apply Nat.lt_of_not_ge
  intro late
  have fixed := (done.stays (i+1) (Nat.le_succ_of_le late)).trans (done.stays i late).symm
  exact move.effective.strict (congrArg (fun z : Pair.State => (z c).cut (B.slice c)) fixed)

/-- The same first completion m bounds every demanded change on the
channel projection and each unsettled source column. A changed column
and a changed channel are independent queries. -/
structure ProgressTo (v : Pair.Trace B) (m : Nat) : Prop where
  first : First v m
  service : RetryService v
  settling : SettledSamples v
  readings : ∀ i, Provider v i
  change : ∀ c n, ¬ Complete (B.slice c) ((v.channel c).cut n) →
    ∃ i, FirstChange (v.channel c).cut n i ∧ i < m ∧ Native.Joint.Advance v c i ∧
      ∀ j, FirstChange (v.channel c).cut n j → j = i
  shared : ∀ c d s n,
    ¬ Native.Joint.Settled ((B.slice c).total d s) (Native.Joint.commonAt v c d s n) →
    ∃ i, FirstChange (Native.Joint.commonAt v c d s) n i ∧ i < m ∧
      Native.Joint.Advance v c i ∧
      ∀ j, FirstChange (Native.Joint.commonAt v c d s) n j → j = i
  quiet : ∀ i, m ≤ i → ∀ c k l, ¬ (v.state i c).waiting (B.slice c) k ∧
    (v.state i c).asks (B.slice c) l k = none

theorem progressTo (cold : v.state 0 = Pair.initial B) (fair : v.Fair)
    (legal : ReadsLegal v) (first : First v m) : ProgressTo v m := by
  have schedule := Native.Joint.contract v cold fair
  obtain ⟨service,settling⟩ := (rawFair_iff v).mp fair
  refine ⟨first,service,settling,(prefixes_iff cold).mp legal,?_,?_,?_⟩
  · intro c n off
    obtain ⟨i,le,flat,move⟩ := schedule.change c n off
    have event : FirstChange (v.channel c).cut n i := ⟨le,flat,move.effective.strict⟩
    exact ⟨i,event,beforeFinish first.1 move,move,fun _ q => q.only event⟩
  · intro c d s n off
    obtain ⟨i,le,flat,move,ne⟩ := schedule.shared c d s n off
    have event : FirstChange (Native.Joint.commonAt v c d s) n i := ⟨le,flat,Ne.symm ne⟩
    exact ⟨i,event,beforeFinish first.1 move,move,fun _ q => q.only event⟩
  · intro i ge c k l
    have done := (first.iff cold i).mp ge
    have ok := (v.channel c).sound i
    exact ⟨Native.Joint.noWaiting ok (done.complete c) k,Closed.stopped ok (done.complete c) l k⟩

theorem progression_iff (cold : v.state 0 = Pair.initial B) :
    (RetryService v ∧ SettledSamples v ∧ ReadsLegal v) ↔
      ∃ m, ProgressTo v m ∧ ∀ n, ProgressTo v n → n = m := by
  constructor
  · rintro ⟨service,samples,legal⟩
    have fair := (rawFair_iff v).mpr ⟨service,samples⟩
    obtain ⟨_,done⟩ := v.actualFinish cold fair
    obtain ⟨m,first⟩ := earliest done
    exact ⟨m,progressTo cold fair legal first,fun _ h => h.first.only first⟩
  · rintro ⟨_,p,_⟩
    exact ⟨p.service,p.settling,(prefixes_iff cold).mpr p.readings⟩

/-- A failed read test has a first bad raw tick and every later
strict monitor continues to report exactly that tick. -/
def ReadFailure (v : Pair.Trace B) :=
  ∃ i, Fault v i ∧ Provider v i ∧ ∀ n, i < n →
    (Q1.Progress.Evening.Monitor.AllWords.atTime v n).strict = some i

theorem failure_iff (cold : v.state 0 = Pair.initial B) :
    ¬ ReadsLegal v ↔ ReadFailure v := by
  constructor
  · intro fail
    have ex : ∃ j, Fault v j := Classical.byContradiction
      (fun none => fail (fun j bad => none ⟨j,bad⟩))
    obtain ⟨j,bad⟩ := ex
    cases report : (Q1.Progress.Evening.Monitor.AllWords.atTime v (j+1)).strict with
    | none =>
      have p := (Q1.Progress.Evening.Monitor.AllWords.provider_iff cold (j+1)).mp report
      exact False.elim ((prefixLegal_iff cold _).mpr p j (Nat.lt_succ_self _) bad)
    | some i =>
      obtain ⟨_,p,h⟩ := (alarm_iff cold (j+1) i).mp report
      exact ⟨i,h,p,fun n lt => (alarm_iff cold n i).mpr ⟨lt,p,h⟩⟩
  · rintro ⟨i,bad,_⟩ legal
    exact legal i bad

/-- Ordered alternatives isolate the earliest finite fault first.
The other two alternatives require quantification over the actual
infinite run. Neither can be concluded from a finite timeout. -/
theorem diagnosis (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) :
    ¬ Entrance.ReadyAt u fit v ↔
      ReadFailure v ∨ (ReadsLegal v ∧ Starvation v) ∨
        (ReadsLegal v ∧ RetryService v ∧ StaleForever v) := by
  rw [← dispatch_iff u fit cold,rawFair_iff]
  constructor
  · intro fail
    by_cases legal : ReadsLegal v
    · by_cases service : RetryService v
      · right
        right
        refine ⟨legal,service,?_⟩
        exact Classical.byContradiction
          (fun no => fail ⟨⟨service,(settled_iff v).mpr no⟩,legal⟩)
      exact .inr (.inl ⟨legal,Classical.byContradiction
        (fun no => service ((retry_iff v).mpr no))⟩)
    exact .inl ((failure_iff cold).mp legal)
  · rintro (read | ⟨_,starve⟩ | ⟨_,_,stale⟩) ⟨⟨service,samples⟩,legal⟩
    · exact (failure_iff cold).mpr read legal
    · exact (retry_iff v).mp service starve
    exact samples.noStale stale

#assert_proof_axioms retryOfFair
#assert_proof_axioms RetryService.each
#assert_proof_axioms retry_iff
#assert_proof_axioms explicitStale
#assert_proof_axioms settledOfVisible
#assert_proof_axioms SettledSamples.noStale
#assert_proof_axioms visibleOfNoStale
#assert_proof_axioms settled_iff
#assert_proof_axioms rawFair_iff
#assert_proof_axioms FirstChange.only
#assert_proof_axioms beforeFinish
#assert_proof_axioms progressTo
#assert_proof_axioms progression_iff
#assert_proof_axioms failure_iff
#assert_proof_axioms diagnosis
#print axioms progressTo
#print axioms diagnosis
end Q1.Progress.Output.Dispatch.Late
