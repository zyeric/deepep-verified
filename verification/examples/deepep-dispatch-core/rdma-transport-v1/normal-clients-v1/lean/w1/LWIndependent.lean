import LWScenario
import LWLiveCases

/-! Five cold executions on one routed, nonempty launch. The four
negative controls drop one raw contract each. The same strict customer
is asked in all rows. The read failures terminate, whereas every finite
observation of the liveness failures is consistent with success. -/
namespace Q1.Progress.Output.Dispatch.Late.Independent
open CommVerify.DeepEP.Normal
open Native.Joint (Isolated withPeer interleave turn)
open Q1.Progress.Evening (AtRead Provider)
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
variable {v : Pair.Trace B} {i x : Nat} {c : D} {l : L} {w : Word}

abbrev good := Native.Joint.Execute.actual B
abbrev starved := Overlooked.run B
abbrev worker := Extra.Reports.trace (B.slice 1)
def stale := interleave (withPeer B 1 worker)

theorem large : 4 < (B.slice 1).total 0 0 := by
  rw [shape.2.2.2.2.1]
  decide

theorem blocked : Isolated B 1 worker stale :=
  Native.Joint.isolate (Extra.Window.counterIssue large).1

theorem stillServed : RetryService stale := by
  apply (retry_iff stale).mpr
  rintro ⟨c,k,n,wait,miss⟩
  have offers : (stale.channel c).FairKind k.kind := by
    by_cases right : c = 1
    · subst c
      exact (blocked.same.service k.kind).mpr (Extra.Reports.schedule _ k.kind)
    exact fun t _ => (blocked.peer c right).1.offered t
  obtain ⟨i,le,hit⟩ := offers k rfl n wait
  have chosen : (stale.offer i).channel = c := by
    apply chooseBusy
    intro quiet
    have pending := wait i le
    rw [← hit,quiet] at pending
    exact pending
  exact miss i le chosen ((congrArg Attempt.site (chosenOffer chosen)).symm.trans hit)

/-- Identify every explicit read on the actual paired clock. No
assumption about the numerical history of that clock is required. -/
theorem explicitRead (p : Proposed stale i c w l x) :
    (∃ r, w = .report 0 r 0) ∧ clipped stale i c w x = 0 := by
  have alt : Native.Joint.Alternates c (stale.channel c) (withPeer B 1 worker c) :=
    Native.Joint.alternating (Native.Joint.starts (B := B) (c := 1) (u := worker) rfl) c
  have side : Native.Joint.side i = c := p.1
  have slot : turn c (i/2) = i := by rw [← side,Native.Joint.turnAt]
  have offer := alt.offers (i/2)
  rw [slot] at offer
  have sample : ((stale.channel c).offer i).sample l = some x := by
    rw [chosenOffer p.1,p.2.1]
  rw [offer] at sample
  have right : c = 1 := by
    apply Classical.byContradiction
    intro ne
    rw [Native.Joint.withOther _ ne] at sample
    have wrong : (none : Option Nat) = some x := sample
    contradiction
  clear side
  subst c
  rw [Native.Joint.withSelf] at sample
  have used : (worker.offer (i/2)).sample l ≠ none := by rw [sample]; intro e; contradiction
  obtain ⟨k,offset,rfl⟩ := Extra.Reports.oldAt (i/2) l used
  have tick : i = turn 1 (18*k + Extra.Reports.pos k) := by rw [← offset,slot]
  have ask := p.ask
  rw [AtRead,tick,blocked.same.states,blocked.same.sites] at ask
  have word : w = .report 0 (Extra.Rows.row k) 0 :=
    Option.some.inj (ask.symm.trans (Extra.Reports.asks large k k 0).2)
  subst w
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [← p.value,tick,blocked.same.loads]
  exact Extra.Reports.old large k

theorem genuine : Origins stale := by
  intro i c w l x j h
  have low := h.2.2.2.1
  rw [(explicitRead h.1).2] at low
  exact Nat.not_lt_zero _ low

theorem unanimous : Votes stale := by
  apply votesOfFlags blocked.start
  intro i c d r l x p
  obtain ⟨_,bad⟩ := (explicitRead p).1
  contradiction

theorem keepsReading : StaleForever stale :=
  Classical.byContradiction (fun no => blocked.missing (visibleOfNoStale no 1))

theorem legalStale : ReadsLegal stale := (legal_iff _).mpr ⟨genuine,unanimous⟩

theorem staleMatches : Approximated payload fits stale :=
  approximated payload fits blocked.start legalStale blocked.never

theorem missesService : ¬ RetryService starved :=
  fun ok => (retry_iff _).mp ok (Overlooked.missed B)

theorem missesVisibility : ¬ SettledSamples stale :=
  fun ok => ok.noStale keepsReading

theorem missesOrigin : ¬ Origins hole :=
  fun ok => ok _ _ _ _ _ _ jumped

theorem missesVote : ¬ Votes split :=
  fun ok => ok _ _ _ divided

theorem illegalHole : ¬ ReadsLegal hole := fun h => missesOrigin ((legal_iff _).mp h).1

theorem illegalSplit : ¬ ReadsLegal split := fun h => missesVote ((legal_iff _).mp h).2

theorem rejectedHole : ¬ Entrance.ReadyAt payload fits hole :=
  fun h => illegalHole ((dispatch_iff (v := hole) payload fits rfl).mpr h).2

theorem rejectedSplit : ¬ Entrance.ReadyAt payload fits split :=
  fun h => illegalSplit ((dispatch_iff (v := split) payload fits rfl).mpr h).2

theorem rejectedStarved : ¬ Entrance.ReadyAt payload fits starved :=
  (Overlooked.contrast payload fits).2.2.2.2.2.2

theorem rejectedStale : ¬ Entrance.ReadyAt payload fits stale :=
  (diagnosis payload fits blocked.start).mpr (.inr (.inr ⟨legalStale,stillServed,keepsReading⟩))

theorem terminates (cold : v.state 0 = Pair.initial B) (fair : v.Fair) : ∃ m, First v m := by
  obtain ⟨_,done⟩ := v.actualFinish cold fair
  exact earliest done

/-- The identical observers account for a token from each channel,
including the fifth ticket of channel 1. -/
theorem query :
    ∃ m n, First good m ∧ m ≤ n ∧
    ∃ p : Provider good n, ∃ done : good.Finished n, ∃ a : Entrance.Source good n payload,
    ∃ q : Entrance.Supplied payload fits p done,
      Entrance.SameGraph payload fits p done a q ∧ q.Indexed ∧ q.Public ∧
      q.Account 0 1 0 1 ∧ q.Account 0 1 0 6 ∧
      Lookup.answer q.observers 0 1 0 1 (.x 7) = some 16 ∧
      Lookup.answer q.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∀ f, Lookup.answer q.observers 1 1 0 6 f = none := by
  obtain ⟨m,n,cut,first,le,_,_,_,p,a,q,_,same,_⟩ := Entrance.runOnce payload fits
  obtain ⟨_,_,_,_,_,firstHit,lastHit,miss⟩ := shape
  refine ⟨m,n,first,le,p,cut.done,a,q,same,q.byKey,q.exported,
    (q.byKey 0 1 0 1).1.mp firstHit,(q.byKey 0 1 0 6).1.mp lastHit,?_,?_,
    fun f => ((q.byKey 1 1 0 6).2 f).mpr miss⟩
  · exact (q.checked.2.1.read 0 1 0 1 (.x 7) 16).mpr
      ⟨firstHit,((DLayout.seedWord B 0 1 0 1 7).trans (by decide +kernel)).symm⟩
  · exact (q.checked.2.1.read 0 1 0 6 (.x 7) 26).mpr
      ⟨lastHit,((DLayout.seedWord B 0 1 0 6 7).trans (by decide +kernel)).symm⟩

structure Table : Prop where
  routes : payload.Routed
  widths : ∀ d, Output.Evening.Fits B d
  hits : wants B 0 1 0 1 ∧ wants B 0 1 0 6
  positive :
    good.state 0 = Pair.initial B ∧ RetryService good ∧ SettledSamples good ∧
    Origins good ∧ Votes good ∧ good.Fair ∧ ReadsLegal good ∧ (∃ m, First good m) ∧
    Entrance.ReadyAt payload fits good
  originOnly :
    hole.state 0 = Pair.initial B ∧ RetryService hole ∧ SettledSamples hole ∧
    ¬ Origins hole ∧ Votes hole ∧ hole.Fair ∧ ¬ ReadsLegal hole ∧ (∃ m, First hole m) ∧
    ¬ Entrance.ReadyAt payload fits hole
  voteOnly :
    split.state 0 = Pair.initial B ∧ RetryService split ∧ SettledSamples split ∧
    Origins split ∧ ¬ Votes split ∧ split.Fair ∧ ¬ ReadsLegal split ∧ (∃ m, First split m) ∧
    ¬ Entrance.ReadyAt payload fits split
  serviceOnly :
    starved.state 0 = Pair.initial B ∧ ¬ RetryService starved ∧ SettledSamples starved ∧
    Origins starved ∧ Votes starved ∧ ¬ starved.Fair ∧ ReadsLegal starved ∧
    (∀ n, ¬ starved.Finished n) ∧ ¬ Entrance.ReadyAt payload fits starved
  visibilityOnly :
    stale.state 0 = Pair.initial B ∧ RetryService stale ∧ ¬ SettledSamples stale ∧
    Origins stale ∧ Votes stale ∧ ¬ stale.Fair ∧ ReadsLegal stale ∧
    (∀ n, ¬ stale.Finished n) ∧ ¬ Entrance.ReadyAt payload fits stale
  bounded : ∀ c, Extra.JointRetry (stale.channel c) 36
  indistinguishable : Approximated payload fits starved ∧ Approximated payload fits stale

theorem table : Table := by
  have ready : Entrance.ReadyAt payload fits good := Entrance.runOnce payload fits
  obtain ⟨fair,legal⟩ := (dispatch_iff (v := good) payload fits rfl).mpr ready
  obtain ⟨service,visible⟩ := (rawFair_iff good).mp fair
  obtain ⟨orig,vote⟩ := (legal_iff good).mp legal
  have gapFair : hole.Fair := Native.extendFair _ _
  have splitFair : split.Fair := Native.extendFair _ _
  obtain ⟨gapService,gapVisible⟩ := (rawFair_iff hole).mp gapFair
  obtain ⟨splitService,splitVisible⟩ := (rawFair_iff split).mp splitFair
  obtain ⟨starvedLegal,starvedVisible,_,_,never,matchesAll,_⟩ := Overlooked.contrast payload fits
  obtain ⟨starvedOrig,starvedVote⟩ := (legal_iff starved).mp starvedLegal
  obtain ⟨_,_,_,_,_,one,six,_⟩ := shape
  exact ⟨routed,fits,⟨one,six⟩,
    ⟨rfl,service,visible,orig,vote,fair,legal,terminates rfl fair,ready⟩,
    ⟨rfl,gapService,gapVisible,missesOrigin,aligned,gapFair,illegalHole,
      terminates rfl gapFair,rejectedHole⟩,
    ⟨rfl,splitService,splitVisible,backed,missesVote,splitFair,illegalSplit,
      terminates rfl splitFair,rejectedSplit⟩,
    ⟨rfl,missesService,starvedVisible,starvedOrig,starvedVote,
      fun f => missesService (retryOfFair f),starvedLegal,never,rejectedStarved⟩,
    ⟨blocked.start,stillServed,missesVisibility,genuine,unanimous,
      fun f => missesVisibility ((rawFair_iff stale).mp f).2,legalStale,blocked.stuck,rejectedStale⟩,
    blocked.retry,matchesAll,staleMatches⟩

#assert_proof_axioms large
#assert_proof_axioms blocked
#assert_proof_axioms stillServed
#assert_proof_axioms explicitRead
#assert_proof_axioms genuine
#assert_proof_axioms unanimous
#assert_proof_axioms keepsReading
#assert_proof_axioms legalStale
#assert_proof_axioms staleMatches
#assert_proof_axioms missesService
#assert_proof_axioms missesVisibility
#assert_proof_axioms missesOrigin
#assert_proof_axioms missesVote
#assert_proof_axioms illegalHole
#assert_proof_axioms illegalSplit
#assert_proof_axioms rejectedHole
#assert_proof_axioms rejectedSplit
#assert_proof_axioms rejectedStarved
#assert_proof_axioms rejectedStale
#assert_proof_axioms terminates
#assert_proof_axioms query
#assert_proof_axioms table
#print axioms query
#print axioms table
end Q1.Progress.Output.Dispatch.Late.Independent
