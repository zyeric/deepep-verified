import LWFairness

/-! Two liveness controls over actual choices. The first has only
current reads and leaves the other channel waiting. The second
alternates, services sites and satisfies bounded vector retry, but the
same lane repeatedly takes an old report. On each run *every* finite
observation agrees with a successful customer on the same launch. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (AtRead Provider Current)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
variable {B : Launch} {v : Pair.Trace B} {c : D}

/-- The witness may depend on the observation length. It must keep the
raw choices through that observation, even ignored candidate samples. -/
def Approximated (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (v : Pair.Trace B) :=
  ∀ n, ∃ z : Pair.Trace B, ∃ m, Viability.PairedSame v z n ∧
    (∀ k, k ≤ n → v.state k = z.state k) ∧
    n < m ∧ ProgressTo z m ∧ Entrance.ReadyAt u fit z

theorem approximated (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (legal : ReadsLegal v)
    (off : ∀ i, ¬ Complete (B.slice c) ((v.channel c).cut i)) : Approximated u fit v := by
  intro n
  have p := (prefixes_iff cold).mp legal n
  have full := (Q1.Progress.Evening.full_iff cold n).mpr ⟨p.accepted,p.words⟩
  obtain ⟨z,same,fair,paths,words⟩ := (Q1.Progress.Evening.full_maximal cold n).mp full
  have start := same.1.symm.trans cold
  have control := (Q1.Progress.Evening.fixed_iff start fair).mpr paths
  have provided (k : Nat) : Provider z k :=
    Q1.Progress.Evening.provide start ((Q1.Progress.Evening.full_iff start k).mpr
      ⟨Q1.Progress.Evening.before control k,words k⟩)
  obtain ⟨_,done⟩ := z.actualFinish start fair
  obtain ⟨m,first⟩ := earliest done
  refine ⟨z,m,same,fun _ le => funext (fun d => (same.channel d).state le),?_,
    progressTo start fair ((prefixes_iff start).mpr provided) first,
    Entrance.scheduled u fit start fair provided⟩
  apply Nat.lt_of_not_ge
  intro le
  apply off m
  rw [Run.cut,(same.channel c).state le]
  exact first.1.complete c

namespace Overlooked

def run (B : Launch) := Native.focus B 0 (Native.single (B.slice 0) [])

theorem right (B : Launch) (i : Nat) : (run B).state i 1 = World.initial (B.slice 1) :=
  Native.unselected (b := B) (c := 0) (Native.single (B.slice 0) []) 1 (by decide) i

theorem busy (B : Launch) (i : Nat) : ¬ Complete (B.slice 1) (((run B).channel 1).cut i) := by
  intro done
  have exited : (((run B).state i 1).scan 0).exited = true := done.exited 0
  rw [right] at exited
  exact Bool.false_ne_true exited

theorem missed (B : Launch) : Starvation (run B) := by
  refine ⟨1,.scan 0,0,?_,?_⟩
  · intro i _
    rw [right]
    rfl
  · intro i _ same _
    exact (by decide : (0 : D) ≠ 1) same

theorem now (B : Launch) (n : Nat) : Current (run B) n := by
  intro c i _
  funext w l
  apply World.latestLane
  change (((run B).offer i).atChannel c).sample l = none
  unfold Choice.atChannel
  split <;> rfl

theorem always (B : Launch) : ReadsLegal (run B) :=
  (prefixes_iff (v := run B) rfl).mpr
    (fun n => Q1.Progress.Evening.provideCurrent rfl (now B n))

theorem settled (B : Launch) : SettledSamples (run B) := by
  refine ⟨0,?_⟩
  intro i _ c w l x p
  exact p.value.symm.trans (congrFun (congrFun (now B (i+1) c i (Nat.lt_succ_self _)) w) l)

theorem contrast (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d) :
    ReadsLegal (run B) ∧ SettledSamples (run B) ∧ Starvation (run B) ∧
    ((run B).channel 0).Fair ∧ (∀ n, ¬ (run B).Finished n) ∧
    Approximated u fit (run B) ∧ ¬ Entrance.ReadyAt u fit (run B) := by
  have left : (run B).channel 0 = Native.single (B.slice 0) [] :=
    Native.selected (b := B) (c := 0) (Native.single (B.slice 0) []) rfl
  refine ⟨always B,settled B,missed B,?_,fun i f => busy B i (f.complete 1),
    approximated u fit rfl (always B) (busy B),?_⟩
  · rw [left]
    exact Native.singleFair _ _
  exact (diagnosis (v := run B) u fit rfl).mpr (.inr (.inl ⟨always B,missed B⟩))

/-- Even on a fixed finite launch the first completion cut of legal
fair runs has no launch-only upper bound. -/
theorem unbounded (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d) (n : Nat) :
    ∃ z : Pair.Trace B, ∃ m, z.state 0 = Pair.initial B ∧ z.Fair ∧ ReadsLegal z ∧ n < m ∧
      First z m ∧ Entrance.ReadyAt u fit z := by
  obtain ⟨z,m,same,_,late,p,ready⟩ := approximated u fit rfl (always B) (busy B) n
  have start : z.state 0 = Pair.initial B := same.1.symm
  obtain ⟨fair,legal⟩ := (dispatch_iff u fit start).mpr ready
  exact ⟨z,m,start,fair,legal,late,p.first,ready⟩

#assert_proof_axioms right
#assert_proof_axioms busy
#assert_proof_axioms missed
#assert_proof_axioms now
#assert_proof_axioms always
#assert_proof_axioms settled
#assert_proof_axioms contrast
#assert_proof_axioms unbounded
#print axioms unbounded
end Overlooked

namespace Repeated
open Native.Joint (Isolated withPeer interleave turn turnAt)
open CreditBridge.Lift
variable {i j x : Nat} {w : Word} {l : L}

abbrev a := Wrap.B.slice 1
abbrev localRun := Extra.Reports.trace a
def delayed := interleave (withPeer Wrap.B 1 localRun)

theorem large : 4 < a.total 0 0 := by decide +kernel

theorem isolated : Isolated Wrap.B 1 localRun delayed :=
  Native.Joint.isolate (Extra.Window.counterIssue large).1

theorem kinds (c : D) (kind : Kind) : (delayed.channel c).FairKind kind := by
  by_cases h : c = 1
  · subst c
    exact (isolated.same.service kind).mpr (Extra.Reports.schedule _ kind)
  exact fun k _ => (isolated.peer c h).1.offered k

theorem service : RetryService delayed := by
  intro c k n wait
  obtain ⟨i,le,hit⟩ := kinds c k.kind k rfl n wait
  have here : (delayed.offer i).channel = c := by
    apply chooseBusy
    intro quiet
    have pending := wait i le
    rw [← hit,quiet] at pending
    exact pending
  rw [Run.site,chosenOffer here] at hit
  exact ⟨i,le,here,hit⟩

/-- On the paired clock each explicit request must be the displaced
report on the second channel. We retain its local retry index. -/
theorem requests (p : Proposed delayed i c w l x) :
    c = 1 ∧ ∃ k, i = turn 1 (18*k + Extra.Reports.pos k) ∧ l = 0 ∧
    w = .report 0 (Extra.Rows.row k) 0 ∧ clipped delayed i c w x = 0 := by
  have choice : Native.Joint.side i = c := p.1
  have slot : i = turn c (i/2) := by rw [← choice,turnAt]
  generalize tick : i/2 = j at slot
  clear tick
  subst i
  have raw := p.2.1
  change ((interleave (withPeer Wrap.B 1 localRun)).offer (turn c j)).offer.sample l = _ at raw
  rw [Native.Joint.turns] at raw
  change ((withPeer Wrap.B 1 localRun c).offer j).sample l = some x at raw
  have onRight : c = 1 := by
    apply Classical.byContradiction
    intro ne
    rw [Native.Joint.withOther _ ne] at raw
    have wrong : (none : Option Nat) = some x := raw
    contradiction
  subst c
  rw [Native.Joint.withSelf] at raw
  obtain ⟨k,rfl,rfl⟩ := Extra.Reports.oldAt j l (a := a) (by change (localRun.offer j).sample l ≠ none; rw [raw]; intro h; contradiction)
  have ask := p.ask
  rw [AtRead,isolated.same.states,isolated.same.sites] at ask
  have actual : w = .report 0 (Extra.Rows.row k) 0 :=
    Option.some.inj (ask.symm.trans (Extra.Reports.asks large k k 0).2)
  subst w
  refine ⟨rfl,k,rfl,rfl,rfl,?_⟩
  rw [← p.value,isolated.same.loads]
  exact Extra.Reports.old large k

theorem noJump (h : Jumped delayed i c w l x j) : False := by
  obtain ⟨_,_,_,_,_,zero⟩ := requests h.1
  have low := h.2.2.2.1
  rw [zero] at low
  exact Nat.not_lt_zero _ low

theorem flag (i : Nat) (c d : D) (r : R) (l : L) :
    (delayed.channel c).values i (.retired d r) l =
      (Word.retired d r).value ((delayed.channel c).cut i) := by
  by_cases ask : AtRead (delayed.channel c) i (.retired d r) l
  · apply Classical.byContradiction
    intro ne
    obtain ⟨y,p,_⟩ := explicitStale (v := delayed) (c := c) ask ne
    obtain ⟨_,_,_,_,eq,_⟩ := requests p
    contradiction
  exact Q1.Progress.Evening.unused ask

theorem legal : ReadsLegal delayed := by
  rintro i (⟨_,_,_,_,_,h⟩ | ⟨c,d,vote⟩)
  · exact noJump h
  apply (lastVote_iff.mp vote).2.2.2
  apply Together.compatible
  apply together _ _ rfl
  intro j _ _ b e r
  simp only [scanRead,flag]

theorem stale : StaleForever delayed :=
  Classical.byContradiction (fun no => isolated.missing (visibleOfNoStale no 1))

theorem contrast :
    ReadsLegal delayed ∧ RetryService delayed ∧ StaleForever delayed ∧
    (∀ c, Extra.JointRetry (delayed.channel c) 36) ∧
    ((delayed.channel 0).Fair ∧ Eventually (fun i =>
      Complete (Wrap.B.slice 0) ((delayed.channel 0).cut i))) ∧
    (∀ n, ¬ delayed.Finished n) ∧ Approximated Wrap.input Wrap.fits delayed ∧
    ¬ Entrance.ReadyAt Wrap.input Wrap.fits delayed :=
  ⟨legal,service,stale,isolated.retry,isolated.peer 0 (by decide),isolated.stuck,
    approximated Wrap.input Wrap.fits isolated.start legal isolated.never,
    (diagnosis Wrap.input Wrap.fits isolated.start).mpr (.inr (.inr ⟨legal,service,stale⟩))⟩

#assert_proof_axioms large
#assert_proof_axioms isolated
#assert_proof_axioms kinds
#assert_proof_axioms service
#assert_proof_axioms requests
#assert_proof_axioms noJump
#assert_proof_axioms flag
#assert_proof_axioms legal
#assert_proof_axioms stale
#assert_proof_axioms contrast
#print axioms contrast
end Repeated
#assert_proof_axioms approximated
end Q1.Progress.Output.Dispatch.Late
