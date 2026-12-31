import LWPromise
import LWBoundary

/-! Public statement for all cold schedules. The graph chosen at n
is shared by all rows. A separate family of logical projections exists
even for a bad or indefinitely pending tape. -/
namespace Q1.Progress.Output.Dispatch.Late.PrefixData
open CommVerify.DeepEP.Normal
open Entrance
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 8200000
variable {B : Launch} (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    {v : Pair.Trace B}

def Completed (v : Pair.Trace B) (m : Nat) :=
  ∃ n, ∃ cut : Cut v n, ∃ h : Provider v n, ∃ a : Source v n u,
    ∃ q : Supplied u fit h cut.done, ∃ control : ControlAt v m n,
      ModelAt u fit h cut.done a q ∧ Timeline control q ∧ Joined m q ∧
      ∀ k, ∀ reached : m ≤ k,
        let p := control.supply k
        let seen := (control.exactCuts k).mp reached
        Preserved q p seen ∧ Joined m (W2.reindex q p seen)

/-- For a supplied graph the only timing inputs are first completion,
the new provider and its finished cut. Neither a complete model nor a
reference construction is needed for this transport. -/
theorem joinedAtCuts {m n k : Nat} {h : Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done) (first : First v m) (p : Provider v k) (stop : v.Finished k) :
    Preserved q p stop ∧ Joined m (W2.reindex q p stop) :=
  ⟨preserved q p stop,joined _ first⟩

theorem completed_iff (m : Nat) : AtFirst u fit v m ↔ Completed u fit v m := by
  constructor
  · rintro ⟨n,cut,h,a,q,control,model,record⟩
    exact ⟨n,cut,h,a,q,control,model,record,joined q control.first,
      fun k le => joinedAtCuts u fit q control.first (control.supply k) ((control.exactCuts k).mp le)⟩
  rintro ⟨n,cut,h,a,q,control,model,record,_⟩
  exact ⟨n,cut,h,a,q,control,model,record⟩

theorem permanent : Permanent u fit v ↔ ∃ m, Completed u fit v m := by
  change (∃ m, AtFirst u fit v m) ↔ _
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,(completed_iff u fit m).mp h⟩
  rintro ⟨m,h⟩
  exact ⟨m,(completed_iff u fit m).mpr h⟩

/-- Here a single good execution must keep every finite choice.
For Preserving, the witness is allowed to depend on n. -/
def Uniform (cold : v.state 0 = Pair.initial B) :=
  ∃ w : Pair.Trace B, ∃ start : w.state 0 = Pair.initial B,
    (∃ m, Completed u fit w m) ∧
    ∀ k, Viability.PairedSame v w k ∧ ∀ mode : _root_.W2.Stream.Mode,
      _root_.W2.Stream.recorded u.bytes cold (mode.policy v) k =
        _root_.W2.Stream.recorded u.bytes start (mode.policy w) k

theorem uniform_iff (cold : v.state 0 = Pair.initial B) :
    Uniform u fit cold ↔ v.Fair ∧ ReadsLegal v := by
  constructor
  · rintro ⟨w,start,⟨m,_,_,_,_,_,control,_⟩,same⟩
    have win := (Timeout.accept start m).mpr ⟨control.supply m,control.first.1⟩
    have kept := (same m).1
    have back : Viability.PairedSame w v m :=
      ⟨kept.1.symm,fun i lt => (kept.2 i lt).symm⟩
    exact (iffSpecified u fit cold).mpr (((monitor u fit start).accepted m).mp win v back)
  intro ok
  exact ⟨v,cold,(permanent u fit).mp (permanent_iff.mp ((iffSpecified u fit cold).mp ok)),
    fun _ => ⟨⟨rfl,fun _ _ => rfl⟩,fun _ => rfl⟩⟩

def Gap (cold : v.state 0 = Pair.initial B) :=
  (∀ n, Preserving u cold fit n) ∧ ¬ Uniform u fit cold

theorem gap (cold : v.state 0 = Pair.initial B) :
    Gap u fit cold ↔ ReadsLegal v ∧ ¬ v.Fair := by
  constructor
  · rintro ⟨all,bad⟩
    have legal := (prefixes_iff cold).mpr (fun n => (preserving_iff u cold fit n).mp (all n))
    exact ⟨legal,fun fair => bad ((uniform_iff u fit cold).mpr ⟨fair,legal⟩)⟩
  rintro ⟨legal,unfair⟩
  exact ⟨fun n => (preserving_iff u cold fit n).mpr ((prefixes_iff cold).mp legal n),
    fun common => unfair ((uniform_iff u fit cold).mp common).1⟩

theorem allPending (cold : v.state 0 = Pair.initial B) :
    Gap u fit cold ↔ ∀ fuel, Online.packed v fuel = (fuel,.pending) := by
  rw [gap,(monitor u fit cold).stalled]
  constructor
  · intro statuses fuel
    have wait := (unresolved u fit cold fuel).mpr
      ⟨(preserving_iff u cold fit fuel).mpr ((Timeout.pending cold fuel).mp (statuses fuel)).1,
       ((Timeout.pending cold fuel).mp (statuses fuel)).2⟩
    exact Prod.ext (((Online.checked u fit cold fuel).pending.mp wait).1) wait
  intro answers fuel
  have last := (Online.checked u fit cold fuel).observed.atStop
  rw [answers] at last
  exact last


structure Report (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  all : ∀ p : Posting v, Logical u cold p
  raw : Records u cold
  earlierReads : StableReads u cold
  extend : ∀ n, Preserving u cold fit n ↔ Provider v n
  answered : ∀ n, Provider v n ↔ Backable cold u fit n
  every : ∀ n, ∀ w : Pair.Trace B, Viability.PairedSame v w n →
    ∀ k, ∀ p : Provider w k, ∀ done : w.Finished k, ∀ q : Supplied u fit p done, Backs cold n q
  fixedFuture : Uniform u fit cold ↔ v.Fair ∧ ReadsLegal v
  inconclusive : Gap u fit cold ↔ ∀ fuel, Online.packed v fuel = (fuel,.pending)
  dropped : Lost u fit cold ↔ ¬ ReadsLegal v
  status : Monitored u fit v
  stops : ∀ budget, Online.Decision u fit v budget (Online.packed v budget)
  success : ∀ budget m, Online.packed v budget = (m,.accepted) ↔ m ≤ budget ∧ Completed u fit v m
  problem : ∀ budget i, (Online.packed v budget).2 = .rejected i ↔
    i < budget ∧ Preserving u cold fit i ∧ ¬ Preserving u cold fit (i+1)
  waiting : ∀ budget, (Online.packed v budget).2 = .pending ↔
    Preserving u cold fit budget ∧ ¬ v.Finished budget

theorem report (cold : v.state 0 = Pair.initial B) : Report u fit v cold := by
  refine ⟨logical u cold,records u cold,stableReads u cold,preserving_iff u cold fit,
    backing_iff cold u fit,fun _ _ same _ _ _ q => backs cold same q,
    uniform_iff u fit cold,allPending u fit cold,lost_iff u fit cold,monitor u fit cold,
    Online.checked u fit cold,?_,loss u fit cold,unresolved u fit cold⟩
  intro budget m
  rw [detected u fit cold,completed_iff]

/-- No completion, fair schedule, prefix test, mapping, completed graph
or read value is an input of this theorem. -/
theorem pipeline (size : Within B) :
    DispatchContract u size.fits ∧
    (∃ m, Completed u size.fits (Native.Joint.Execute.actual B) m) ∧
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B,
      Report u size.fits w init ∧ (w.Fair ∧ ReadsLegal w ↔ ∃ m, Completed u size.fits w m)) ∧
    ∀ f : Nat → Choice, StreamResult u size.fits f ∧ Report u size.fits (play B f) rfl ∧
      (RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
        ∃ m, Completed u size.fits (play B f) m) := by
  obtain ⟨entry,example0,traces,tapes⟩ := verifiedAll u size
  refine ⟨entry,(permanent u size.fits).mp example0,?_,?_⟩
  · intro w init
    exact ⟨report u size.fits init,(traces w init).1.trans (permanent u size.fits)⟩
  intro f
  exact ⟨(tapes f).1,report u size.fits rfl,(tapes f).2.trans (permanent u size.fits)⟩

#assert_proof_axioms joinedAtCuts
#assert_proof_axioms completed_iff
#assert_proof_axioms permanent
#assert_proof_axioms uniform_iff
#assert_proof_axioms gap
#assert_proof_axioms allPending
#assert_proof_axioms report
#assert_proof_axioms pipeline
#print axioms pipeline
end Q1.Progress.Output.Dispatch.Late.PrefixData
