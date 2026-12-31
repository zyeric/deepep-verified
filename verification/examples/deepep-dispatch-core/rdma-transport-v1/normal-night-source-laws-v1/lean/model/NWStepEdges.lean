import NWLog

/-!
A read can be checked with the two changes of its own counter that enter
or leave its observed level. A jump over the level would require the same
edge to be both present and absent. No source identity or read value from
the execution occurs in the two tests. The execution must be consistent.
-/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll

open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Backed)
open Pulse (Node Reads Writes key number clock)

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {B : Launch} {v : Pair.Trace B} {m i j : Nat} {c : D} {w : Word} {l : L}
  {Y : Execution Node Nat} {a b r : Node}

private theorem earlierValue (wa : Writes v m a) (wb : Writes v m b)
    (loc : key a = key b) (lt : clock a < clock b) : number v a < number v b := by
  cases a with
  | get => exact False.elim wa
  | put d z t =>
    cases b with
    | get => exact False.elim wb
    | put e u k =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj loc
      exact wb.2 t lt

/-- A positive strict write precedes the read exactly when its value
is at most the real value in the given consistent graph. -/
theorem signalCause_iff (ok : Consistent (issuer v m) Y)
    (rd : Reads v m r) (wr : Writes v m a) (same : key a = key r)
    (pos : 0 < clock a) :
    Y.cause a r ↔ number v a ≤ Y.readValue r := by
  have read : (issuer v m).access r = .read := Pulse.rd.mpr rd
  have actual := Pulse.wr.mp (ok.rfIsWrite read)
  have loc : key (Y.readsFrom r) = key r := ok.rfSameAddress read
  have sync : Y.cause (Y.readsFrom r) r := ok.directSyncCausal read actual rd loc
  have value : Y.readValue r = number v (Y.readsFrom r) := ok.valueAgreement read
  rw [value]
  have addr := same.trans loc.symm
  rcases Nat.lt_trichotomy (clock a) (clock (Y.readsFrom r)) with before | eq | later
  · exact iff_of_true (ok.causeTrans (issued ok wr actual addr pos before) sync)
      (Nat.le_of_lt (earlierValue wr actual addr before))
  · rw [Pulse.writerKey wr actual addr eq]
    exact iff_of_true sync (Nat.le_refl _)
  · exact iff_of_false (fun edge => ok.noOlderSource read edge (chronology ok actual wr addr.symm later))
      (Nat.not_le_of_lt (earlierValue actual wr addr.symm later))

/-- A single update checked against one effective sample. -/
def StepEdges (v : Pair.Trace B) (Y : Execution Node Nat)
    (c : D) (w : Word) (i : Nat) (l : L) (j : Nat) : Prop :=
  let lo := w.value ((v.channel c).cut j)
  let hi := w.value ((v.channel c).cut (j+1))
  let q := (v.channel c).values i w l
  let edge := Y.cause (.put c w (j+1)) (.get c w i l)
  (lo < q → q ≤ hi → edge) ∧ (lo ≤ q → q < hi → ¬edge)

def EdgeChecks (v : Pair.Trace B) (m : Nat) (Y : Execution Node Nat) : Prop :=
  ∀ c w i l, Reads v m (.get c w i l) → ∀ j, j < m → StepEdges v Y c w i l j

private theorem startZero (cold : v.state 0 = Pair.initial B) (c : D) (w : Word) :
    w.value ((v.channel c).cut 0) = 0 := by
  have h : (v.channel c).state 0 = World.initial (B.slice c) := congrFun cold c
  rw [Run.cut,h,Evening.Interval.zero]

/-- The two signs of the test are incompatible at any jump over a sample.
This obtains history even before consistency has been supplied. -/
theorem EdgeChecks.history (edges : EdgeChecks v m Y)
    (cold : v.state 0 = Pair.initial B) : Backed v m := by
  intro c i active w l asks
  have h : (v.channel c).state 0 = World.initial (B.slice c) := congrFun cold c
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,earlier,low,high⟩ := (Evening.Interval.absent_iff h i w l).mp bad
  have p := edges c w i l ⟨active,asks⟩ j (Nat.lt_trans earlier active)
  exact p.2 (Nat.le_of_lt low) high (p.1 low (Nat.le_of_lt high))

private theorem crossing (f : Nat → Nat) (q : Nat) (zero : f 0 = 0)
    (pos : 0 < q) (n : Nat) (last : q ≤ f n) :
    ∃ j, j < n ∧ f j < q ∧ q ≤ f (j+1) := by
  induction n with
  | zero =>
    rw [zero] at last
    exact False.elim (Nat.not_lt_of_ge last pos)
  | succ n ih =>
    by_cases h : q ≤ f n
    · obtain ⟨j,lt,low,high⟩ := ih h
      exact ⟨j,Nat.lt_succ_of_lt lt,low,high⟩
    exact ⟨n,Nat.lt_succ_self _,Nat.lt_of_not_ge h,last⟩

private theorem readAtCut (ok : Consistent (issuer v m) Y)
    (rd : Reads v m (.get c w i l)) :
    ∃ t, t ≤ m ∧ w.value ((v.channel c).cut t) = Y.readValue (.get c w i l) := by
  have read : (issuer v m).access (.get c w i l) = .read := Pulse.rd.mpr rd
  have wr := Pulse.wr.mp (ok.rfIsWrite read)
  have loc : key (Y.readsFrom (.get c w i l)) = (c,w) := ok.rfSameAddress read
  have value : Y.readValue (.get c w i l) = number v (Y.readsFrom (.get c w i l)) :=
    ok.valueAgreement read
  rw [value]
  generalize Y.readsFrom (.get c w i l) = a at wr loc ⊢
  cases a with
  | get => exact False.elim wr
  | put d z j =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj loc
    exact ⟨j,wr.1,rfl⟩

theorem sampleOfStepEdges (cold : v.state 0 = Pair.initial B)
    (ok : Consistent (issuer v m) Y) (rd : Reads v m (.get c w i l))
    (edges : ∀ j, j < m → StepEdges v Y c w i l j) :
    Y.readValue (.get c w i l) = (v.channel c).values i w l := by
  let f := fun j => w.value ((v.channel c).cut j)
  let q := (v.channel c).values i w l
  let actual := Y.readValue (.get c w i l)
  have start : f 0 = 0 := startZero cold c w
  have step (j : Nat) (lt : j < m) (incr : f j < f (j+1)) :
      Y.cause (.put c w (j+1)) (.get c w i l) ↔ f (j+1) ≤ actual :=
    signalCause_iff ok rd (Pulse.signal_iff.mpr ⟨lt,incr⟩) rfl (Nat.succ_pos _)
  change actual = q
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro gap
    obtain ⟨t,tm,equal⟩ := readAtCut ok rd
    have eq : f t = actual := equal
    obtain ⟨j,lt,low,high⟩ := crossing f (q+1) start (Nat.succ_pos _) t
      (Nat.succ_le_of_lt (Nat.lt_of_lt_of_eq gap eq.symm))
    have jm := Nat.lt_of_lt_of_le lt tm
    have le : f (j+1) ≤ f t := Q1.Progress.Evening.monotone (v.channel c) w lt
    have e := (step j jm (Nat.lt_of_lt_of_le low high)).mpr (Nat.le_trans le (Nat.le_of_eq eq))
    exact (edges j jm).2 (Nat.le_of_lt_succ low) (Nat.lt_of_succ_le high) e
  · apply Nat.le_of_not_gt
    intro gap
    have bound : q ≤ f i := Evening.Interval.upper _ _ _ _
    obtain ⟨j,lt,low,high⟩ := crossing f q start (Nat.lt_of_le_of_lt (Nat.zero_le _) gap) i bound
    have jm := Nat.lt_trans lt rd.1
    have e := (edges j jm).1 low high
    exact Nat.not_le_of_lt gap (Nat.le_trans high ((step j jm (Nat.lt_of_lt_of_le low high)).mp e))

theorem EdgeChecks.tape (edges : EdgeChecks v m Y)
    (cold : v.state 0 = Pair.initial B) (ok : Consistent (issuer v m) Y) :
    Tape v m Y := by
  refine ⟨ok,?_⟩
  intro r rd
  cases r with
  | put => exact False.elim rd
  | get c w i l =>
    exact sampleOfStepEdges cold ok rd (edges c w i l rd)

theorem Tape.edgeChecks (t : Tape v m Y) : EdgeChecks v m Y := by
  intro c w i l rd j lt
  have value := t.sampled _ rd
  have check (inc : w.value ((v.channel c).cut j) < w.value ((v.channel c).cut (j+1))) :
      Y.cause (.put c w (j+1)) (.get c w i l) ↔
        w.value ((v.channel c).cut (j+1)) ≤ (v.channel c).values i w l := by
    have h := signalCause_iff t.valid rd (Pulse.signal_iff.mpr ⟨lt,inc⟩) rfl (Nat.succ_pos _)
    rw [value] at h
    exact h
  constructor
  · intro low high
    obtain ⟨k,_,eq⟩ := readAtCut t.valid rd
    have pick : w.value ((v.channel c).cut k) = (v.channel c).values i w l := eq.trans value
    have lt' : j < k := Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt low
      (Nat.le_trans (Nat.le_of_eq pick.symm) (Q1.Progress.Evening.monotone (v.channel c) w le)))
    exact (check (Nat.lt_of_lt_of_le low high)).mpr
      (Nat.le_trans (Q1.Progress.Evening.monotone (v.channel c) w lt') (Nat.le_of_eq pick))
  · intro low high edge
    exact Nat.not_le_of_lt high ((check (Nat.lt_of_le_of_lt low high)).mp edge)

theorem tapeIffStepEdges (cold : v.state 0 = Pair.initial B) :
    Tape v m Y ↔ Consistent (issuer v m) Y ∧ EdgeChecks v m Y :=
  ⟨fun t => ⟨t.valid,t.edgeChecks⟩,fun h => h.2.tape cold h.1⟩

/-- Access the caller graph only on the first prefix containing this read.
In particular, no delayed future write is inspected by this condition. -/
def IssueEdges (v : Pair.Trace B) (X : Execution Node Nat) : Prop :=
  ∀ c w i l, AtRead (v.channel c) i w l →
    ∀ j, j ≤ i → StepEdges v (part v X (i+1)) c w i l j

theorem streamIffIssueEdges (cold : v.state 0 = Pair.initial B) :
    Stream v Y ↔ (∀ n, Consistent (issuer v n) (part v Y n)) ∧ IssueEdges v Y := by
  constructor
  · intro s
    exact ⟨s.cuts, fun c w i l ask j le =>
      (s.tape (i+1)).edgeChecks c w i l ⟨Nat.lt_succ_self _,ask⟩ j (Nat.lt_succ_of_le le)⟩
  · rintro ⟨valid,checks⟩
    refine ⟨valid,?_⟩
    intro c w i l ask
    exact sampleOfStepEdges (Y := part v Y (i+1)) (m := i+1) cold (valid (i+1)) (c := c) (w := w) (i := i) (l := l)
      ⟨Nat.lt_succ_self _,ask⟩ (fun j lt => checks c w i l ask j (Nat.le_of_lt_succ lt))

/-- For a threshold t, the strict change from below t to at least t
is unique. Apply at t=q for entry and at t=q+1 for exit. -/
theorem levelChange_unique {k q : Nat}
    (left : w.value ((v.channel c).cut j) < q)
    (right : q ≤ w.value ((v.channel c).cut (j+1)))
    (left' : w.value ((v.channel c).cut k) < q)
    (right' : q ≤ w.value ((v.channel c).cut (k+1))) : j = k := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun lt => Nat.not_le_of_lt left
      (Nat.le_trans right' (Q1.Progress.Evening.monotone (v.channel c) w lt)))
  · exact Nat.le_of_not_gt (fun lt => Nat.not_le_of_lt left'
      (Nat.le_trans right (Q1.Progress.Evening.monotone (v.channel c) w lt)))

#assert_proof_axioms sampleOfStepEdges
#assert_proof_axioms streamIffIssueEdges
#assert_proof_axioms levelChange_unique
#assert_proof_axioms signalCause_iff
#assert_proof_axioms EdgeChecks.history
#assert_proof_axioms EdgeChecks.tape
#assert_proof_axioms Tape.edgeChecks
#assert_proof_axioms tapeIffStepEdges
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
