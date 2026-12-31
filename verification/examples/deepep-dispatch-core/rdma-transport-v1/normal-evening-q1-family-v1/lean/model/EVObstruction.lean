import EVRequired
import EVDrop
import EVCall
import EVCopies

/-! Suppress just ONE channel/site pair. All legal-prefix checks and
visibility still hold. The missing pair is shown to wait continuously,
so the given trace is genuinely missing its own weak fairness duty. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Omit

open Q1.Progress.Evening (Current Provider)
open Independent (B fits)
set_option maxRecDepth 65536
set_option maxHeartbeats 19000000

variable {L0 : Launch} {v : Pair.Trace L0} {c : D} {k : Site}

def Required (L0 : Launch) (c : D) (k : Site) :=
  ∀ v : Pair.Trace L0, v.state 0 = Pair.initial L0 → ∀ m, v.Finished m →
    ∃ i, i < m ∧ (v.channel c).site i = k

structure Missing (L0 : Launch) (c : D) (k : Site) (f : Nat → Choice) : Prop where
  current : ∀ n, Current (play L0 f) n
  accepted : Accepted L0 f
  stable : SettledSamples (play L0 f)
  absent : ∀ n, ((play L0 f).channel c).site n ≠ k
  stuck : ∃ n, ∀ i, n ≤ i → ((play L0 f).state i c).waiting (L0.slice c) k
  exact : ∀ b j, ((play L0 f).channel b).Offered j ↔ (b,j) ≠ (c,k)
  classes : ∀ b a, ((play L0 f).channel b).FairKind a ↔ b ≠ c ∨ a ≠ k.kind
  unfinished : ∀ m, ¬ (play L0 f).Finished m

theorem missing (busy : k ≠ .idle) (need : Required L0 c k) :
    ∃ f, Missing L0 c k f := by
  obtain ⟨f,latest,reads,stable,absent,present⟩ :=
    removePairs L0 (fun pair => pair = (c,k))
      (decision := fun p => inferInstanceAs (Decidable (p = (c,k))))
      (fun b eq => busy (congrArg Prod.snd eq.symm))
  let w := play L0 f
  have never : ∀ i, (w.channel c).site i ≠ k :=
    fun i hit => absent c i (Prod.ext rfl hit)
  have off : ∀ m, ¬ w.Finished m := by
    intro m h
    obtain ⟨i,_,hit⟩ := need w rfl m h
    exact never i hit
  have lost : ¬ (w.channel c).Offered k := by
    intro hit
    have all (b : D) (a : Kind) : (w.channel b).FairKind a := by
      intro j _
      by_cases eq : (b,j) = (c,k)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact hit
      exact present b j eq
    have live : w.Fair :=
      fun b => ⟨all b _,visibleOfNoStale stable.noStale b,all b _,all b _⟩
    obtain ⟨m,done⟩ := w.actualFinish rfl live
    exact off m done
  have starved : ∃ n, ∀ i, n ≤ i → (w.state i c).waiting (L0.slice c) k := by
    apply Classical.byContradiction
    intro no
    apply lost
    intro n waits
    exact (no ⟨n,waits⟩).elim
  have exact0 (b j) : (w.channel b).Offered j ↔ (b,j) ≠ (c,k) := by
    refine ⟨fun supply eq => ?_,present b j⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact lost supply
  refine ⟨f,latest,(accepted_iff (v := w) rfl).mpr reads,stable,never,starved,exact0,?_,off⟩
  intro b a
  constructor
  · intro fair
    by_cases eq : b = c
    · subst b
      exact .inr fun same => lost (fair k same.symm)
    exact .inl eq
  intro other j kind
  apply (exact0 b j).mpr
  intro bad
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj bad
  exact other.elim (fun no => no rfl) (fun no => no kind.symm)

/-- Transport: an actual cumulative endpoint remains. Copy: the very
same batch/upper bound remains. For a start, this token is still
unpacked. For any other request retain its continuous wait. -/
def Retained (v : Pair.Trace L0) (c : D) (site : Site) :=
  match site with
  | .deliver d s => ∃ x n, ∀ k, n ≤ k → x ∈ (WireLog.cutAt v k).data c d s
  | .apply d s => ∃ x n, ∀ k, n ≤ k → x ∈ (WireLog.cutAt v k).grants c d s
  | .waitCopy d r => ∃ b n, ∀ k, n ≤ k → (WireLog.cutAt v k).forwardCopy c d r = some b
  | .finishRead d r => ∃ q n, ∀ k, n ≤ k → (WireLog.cutAt v k).receiverCopy c d r = some q
  | .start s t => ∃ n, ∀ k, n ≤ k → ((v.state k c).tx s).packed t = false
  | _ => ∃ n, ∀ k, n ≤ k → (v.state k c).waiting (L0.slice c) site

theorem retained {f : Nat → Choice} (lost : Missing L0 c k f) : Retained (play L0 f) c k := by
  let w := play L0 f
  have init : w.state 0 = Pair.initial L0 := rfl
  obtain ⟨n,wait⟩ := lost.stuck
  have active := wait n (Nat.le_refl _)
  cases k <;> try exact ⟨n,wait⟩
  case deliver d s =>
    have ne := (WireLog.data_pending_iff w n c d s).mpr active
    cases eq : (WireLog.cutAt w n).data c d s with
    | nil => exact (ne eq).elim
    | cons x xs =>
      have mem : x ∈ (WireLog.cutAt w n).data c d s := by simp [eq]
      obtain ⟨⟨i,lt,put⟩,_⟩ := ((Transit.queued init n).data c d s x).mp mem
      refine ⟨x,n,?_⟩
      intro k ge
      apply ((Transit.queued init k).data c d s x).mpr
      refine ⟨⟨i,Nat.lt_of_lt_of_le lt ge,put⟩,?_⟩
      rintro ⟨j,_,hit⟩
      exact lost.absent j ((Extra.Fifo.effects (w.channel c) d s j).2.1 hit.1).1
  case apply d s =>
    have ne := (WireLog.credit_pending_iff w n c d s).mpr active
    cases eq : (WireLog.cutAt w n).grants c d s with
    | nil => exact (ne eq).elim
    | cons x xs =>
      have mem : x ∈ (WireLog.cutAt w n).grants c d s := by simp [eq]
      obtain ⟨⟨i,lt,put⟩,_⟩ := ((Transit.queued init n).credit c d s x).mp mem
      refine ⟨x,n,?_⟩
      intro k ge
      apply ((Transit.queued init k).credit c d s x).mpr
      refine ⟨⟨i,Nat.lt_of_lt_of_le lt ge,put⟩,?_⟩
      rintro ⟨j,_,hit⟩
      exact lost.absent j ((Extra.Fifo.effects (w.channel c) d s j).2.2 hit.1).1
  case waitCopy d r =>
    have pending := (WireLog.forwardCopy_waiting_iff w n c d r).mpr active
    cases eq : (WireLog.cutAt w n).forwardCopy c d r with
    | none => simp [eq] at pending
    | some b =>
      refine ⟨b,n,?_⟩
      intro k ge
      induction ge with
      | refl => exact eq
      | @step i _ ih => exact Transit.ownerKeep ih (lost.absent i)
  case finishRead d r =>
    have pending : ((WireLog.cutAt w n).receiverCopy c d r).isSome = true := active
    cases eq : (WireLog.cutAt w n).receiverCopy c d r with
    | none => simp [eq] at pending
    | some q =>
      refine ⟨q,n,?_⟩
      intro k ge
      induction ge with
      | refl => exact eq
      | @step i _ ih => exact Transit.receiverKeep ih (lost.absent i)
  case start s t => exact ⟨n,fun j ge => (wait j ge).2.1⟩

def Gap (k : Site) :=
  ∃ f, Missing B 1 k f ∧
    let w := play B f
    Retained w 1 k ∧
    (∀ b, Transit.Served w b ↔ b ≠ 1 ∨ Kind.transport ≠ k.kind) ∧
    (∀ b, Transit.Copied w b ↔ b ≠ 1 ∨ Kind.copy ≠ k.kind) ∧
    (∀ n, ∃ w' m, Viability.PairedSame w w' n ∧ n < m ∧
      Timeline Independent.payload fits w' m) ∧
    ¬ ∃ m, Timeline Independent.payload fits w m

theorem gap (busy : k ≠ .idle) (need : Required B 1 k) : Gap k := by
  obtain ⟨f,case0⟩ := missing busy need
  let w := play B f
  have init : w.state 0 = Pair.initial B := rfl
  have legal : ReadsLegal w := (accepted_iff init).mp case0.accepted
  refine ⟨f,case0,retained case0,fun b => (Transit.transport_iff init b).symm.trans (case0.classes b _),
    fun b => (Transit.copies_iff b).symm.trans (case0.classes b _),?_,?_⟩
  · intro n
    have check := (checked_iff init n).mpr ((prefixes_iff init).mp legal n)
    obtain ⟨w',m,prefix0,win⟩ := (prefix_iff Independent.payload fits init n).mp check
    have cold := (win.progress.readings m).cold
    have line := (timeline_iff Independent.payload fits cold m).mpr win
    refine ⟨w',m,prefix0,?_,line⟩
    apply Nat.lt_of_not_ge
    intro le
    have complete := ((line.2.2 n).2.1).mpr le
    apply case0.unfinished n
    have same := WireLog.stateAcross prefix0 (Nat.le_refl n)
    exact DispatchNegative.Lag.transferFinish init same.symm complete
  rintro ⟨m,win⟩
  exact case0.unfinished m win.1.progress.first.1

theorem five :
    Gap (.deliver 0 0) ∧ Gap (.apply 0 0) ∧ Gap (.waitCopy 0 1) ∧
    Gap (.finishRead 0 1) ∧ Gap (.start 0 0) :=
  ⟨gap (by decide) (fun _ init _ done => (requiredOnOne init done).1),
    gap (by decide) (fun _ init _ done => (requiredOnOne init done).2.1),
    gap (by decide) (fun _ init _ done => (requiredOnOne init done).2.2.1),
    gap (by decide) (fun _ init _ done => (requiredOnOne init done).2.2.2.1),
    gap (by decide) (fun _ init _ done => (requiredOnOne init done).2.2.2.2)⟩

#assert_proof_axioms missing
#assert_proof_axioms retained
#assert_proof_axioms gap
#assert_proof_axioms five
#print axioms five
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Omit
