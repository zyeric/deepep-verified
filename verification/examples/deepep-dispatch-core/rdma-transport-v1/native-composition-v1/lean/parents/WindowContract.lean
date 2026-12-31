import WindowBlock

/-! Only demand credit observations when the still-uncredited suffix
exceeds four. The total and the issued count suffice for this test.
There is no Ready predicate, successful payment or completed scan among
the premises. -/
namespace Q1.Progress.Extra.Window
open Checkpoint

variable {a : Input} {u : Run a} {d : D} {s : S} {r : R} {n : Nat}

def Request (a : Input) (d : D) (r : R) (s : S) (b : Scanner) :=
  Report r s b ∧ b.issued s + 4 < a.total d s

def Column (u : Run a) (d : D) (r : R) (s : S) :=
  Response u (.scan d) (atBoard u d (Request a d r s)) (observed u d r s)

structure Fair (u : Run a) : Prop extends Base u where
  vote : ∀ d r, VoteAt u d r
  column : ∀ d r s, Column u d r s

theorem actual (hit : SameTry u (.scan d) (atBoard u d (Request a d r s)) n) :
    (u.state n).asks a (N9.CoordinatorWindow.Projected.activeLane s) (u.site n) =
      some (.report d r s) :=
  actualColumn u d ⟨hit.1,hit.2.1⟩

theorem short (fits : a.total d s ≤ 4) : Column u d r s := by
  intro visits
  obtain ⟨i,_,_,_,late⟩ := visits 0
  exact (Nat.not_lt_of_ge (Nat.le_trans fits (Nat.le_add_left _ _)) late).elim

theorem needed (steady : Plateau u n) (big : ((u.cut n).link d s).issued+4 < a.total d s)
    (h : Column u d r s) : ReportAt u d r s := by
  intro active t
  have withSpace : Often (SameTry u (.scan d) (atBoard u d (Request a d r s))) := by
    intro m
    obtain ⟨i,late,site,pre⟩ := active (max n m)
    refine ⟨i,by omega,site,pre,?_⟩
    change ((u.cut i).link d s).issued + 4 < a.total d s
    rw [steady.same i (by omega)]
    exact big
  obtain ⟨i,hi,⟨hit,pre,_⟩,ok⟩ := h withSpace t
  exact ⟨i,hi,⟨hit,pre⟩,ok⟩

theorem Fair.completes (h : Fair u) : Eventually (fun i => Complete a (u.cut i)) := by
  obtain ⟨k,fixed⟩ := u.settles
  refine ⟨k,fun i hi => ?_⟩
  have steady : Plateau u i := ⟨fun j hj => fixed j i (by omega) hi⟩
  apply Classical.byContradiction
  intro undone
  rcases failure (u.valid i) (h.toBase.silent steady) undone with
    ⟨src,dst,jam⟩ | ⟨_,dst,closing⟩
  · apply steady.blockIssue (h.toBase.schedules (.issue dst src)) _ jam.active
    exact fun r => needed steady jam.gap (h.column _ r _)
  · exact steady.blockExit (h.toBase.schedules (.exit dst)) (h.vote dst) closing

theorem Fair.original (h : Fair u) : u.Fair := by
  refine ⟨h.workers.scheduled,?_,h.transport,h.copies⟩
  intro w l _
  obtain ⟨k,done⟩ := h.completes
  refine ⟨k,fun i hi ask => ?_⟩
  rw [noRead (u.sound i) (done i hi)] at ask
  contradiction

theorem Fair.service (h : Fair u) : Service a u.cut := h.original.service

theorem ofOriginal (h : u.Fair) : Fair u := by
  refine ⟨⟨Run.workers_iff.mpr h.scheduled,ordinaryOfLatest h.visible,h.delivery,h.copies⟩,
    fun d => (fromLatest u d h.visible).1,?_⟩
  intro d r s repeated
  apply (repeated.eventually h.visible.fresh).weaken
  intro i e
  refine ⟨e.1,?_⟩
  unfold observed
  rw [e.2]; exact Nat.min_le_right _ _

theorem iff_fair : Fair u ↔ u.Fair := ⟨Fair.original,ofOriginal⟩

/-- No report-read premise is needed on short columns. -/
theorem shortFinish (base : Base u) (flags : ∀ d, FlagReads u d)
    (fits : ∀ d s, a.total d s ≤ 4) : Eventually (fun i => Complete a (u.cut i)) :=
  Fair.completes ⟨base,flags,fun d _ s => short (fits d s)⟩

open Fifo

theorem pair {b : Launch} (v : Pair.Trace b) (initial : v.state 0 = Pair.initial b)
    (fair : ∀ c, Fair (v.channel c)) :
    ∃ j, v.Finished j ∧ ∀ c d s,
      history (submitted (v.channel c) d s) j = history (landed (v.channel c) d s) j ∧
      history (issued (v.channel c) d s) j = history (applied (v.channel c) d s) j ∧
      ∀ t, t+4 < (b.slice c).total d s → Payment v c d s j t :=
  Local.pair v initial fun c => Local.iff_fair.mpr (fair c).original

theorem client (b : Launch) :
    let v := Pair.client b
    (∀ c, Fair (v.channel c)) ∧ ∃ j, v.Finished j ∧
      ∀ c d s t, t+4 < (b.slice c).total d s → Payment v c d s j t := by
  have f c := ofOriginal ((Pair.runLaunch b).1 c)
  obtain ⟨i,done,account⟩ := pair _ rfl f
  exact ⟨f,i,done,fun c d s => (account c d s).2.2⟩

#assert_proof_axioms actual
#assert_proof_axioms needed
#assert_proof_axioms Fair.completes
#assert_proof_axioms Fair.service
#assert_proof_axioms iff_fair
#assert_proof_axioms shortFinish
#assert_proof_axioms pair
#assert_proof_axioms client
end Q1.Progress.Extra.Window
