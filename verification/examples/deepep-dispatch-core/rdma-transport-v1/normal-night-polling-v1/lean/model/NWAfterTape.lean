import NWLogPrefix
import ProgressResult

/-! One checked finite tape suffices after the trace stops requesting reads.
The consumer supplies the existing Closed.stopped lemma. -/

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll

open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead)
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable (silent : ∀ {a : Input} {x : World}, x.Sound a → Complete a (x.cut a) →
  ∀ l : L, ∀ s : Site, x.asks a l s = none)

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
  {m n : Nat}

include silent in
theorem readBeforeFinish (done : v.Finished m) {c : D} {i : Nat} {w : Word} {l : L}
    (ask : AtRead (v.channel c) i w l) : i < m := by
  apply Nat.lt_of_not_ge
  intro late
  let z := v.channel c
  have full : Complete (B.slice c) (z.cut i) := by
    rw [Run.cut, z.stays (done.complete c) i late]
    exact done.complete c
  have quiet := silent (z.sound i) full l (z.site i)
  have impossible : none = some w := quiet.symm.trans ask
  contradiction

include silent in
theorem readsAfterFinish (done : v.Finished m) (le : m ≤ n) (a : Pulse.Node) :
    Pulse.Reads v n a ↔ Pulse.Reads v m a := by
  cases a with
  | put => exact Iff.rfl
  | get c w i l =>
    change (i < n ∧ AtRead (v.channel c) i w l) ↔ (i < m ∧ AtRead (v.channel c) i w l)
    exact ⟨fun h => ⟨readBeforeFinish silent done h.2, h.2⟩,
      fun h => ⟨Nat.lt_of_lt_of_le h.1 le, h.2⟩⟩

theorem writesAfterFinish (done : v.Finished m) (le : m ≤ n) (a : Pulse.Node) :
    Pulse.Writes v n a ↔ Pulse.Writes v m a := by
  cases a with
  | get => exact Iff.rfl
  | put c w j =>
    constructor
    · intro wr
      refine ⟨Nat.le_of_not_gt ?_, wr.2⟩
      intro late
      have same : w.value ((v.channel c).cut j) = w.value ((v.channel c).cut m) :=
        congrArg (fun s : World => w.value (s.cut (B.slice c)))
          (congrFun (done.stays j (Nat.le_of_lt late)) c)
      exact (Nat.ne_of_lt (wr.2 m late)) same.symm
    · intro wr
      exact ⟨Nat.le_trans wr.1 le, wr.2⟩

private theorem liveAtCut (v : Pair.Trace B) (n : Nat) (a : Pulse.Node) :
    Pulse.live v n n a ↔ Pulse.Writes v n a ∨ Pulse.Reads v n a := by
  refine ⟨And.right, ?_⟩
  intro h
  refine ⟨?_, h⟩
  rcases h with wr | rd
  · exact (writeAt.mp wr).1
  · cases a with
    | put => exact False.elim rd
    | get c w i l => exact Nat.succ_le_of_lt rd.1

include silent in
theorem issuerAfterFinish (done : v.Finished m) (le : m ≤ n) :
    issuer v n = issuer v m := by
  have writes : Pulse.Writes v n = Pulse.Writes v m :=
    funext fun a => propext (writesAfterFinish done le a)
  have reads : Pulse.Reads v n = Pulse.Reads v m :=
    funext fun a => propext (readsAfterFinish silent done le a)
  have adj : Adjacent v n = Adjacent v m := by
    funext a b
    simp only [Adjacent, writes]
  have access : (Pulse.code v n).access = (Pulse.code v m).access := by
    funext a
    by_cases rd : Pulse.Reads v m a
    · have rd' : Pulse.Reads v n a := (readsAfterFinish silent done le a).mpr rd
      simp only [Pulse.code, ite_eq_left rd, ite_eq_left rd']
    · have rd' : ¬ Pulse.Reads v n a := mt (readsAfterFinish silent done le a).mp rd
      by_cases wr : Pulse.Writes v m a
      · have wr' : Pulse.Writes v n a := (writesAfterFinish done le a).mpr wr
        simp only [Pulse.code, ite_eq_right rd, ite_eq_right rd', ite_eq_left wr, ite_eq_left wr']
      · have wr' : ¬ Pulse.Writes v n a := mt (writesAfterFinish done le a).mp wr
        simp only [Pulse.code, ite_eq_right rd, ite_eq_right rd', ite_eq_right wr, ite_eq_right wr']
  change { Pulse.code v m with access := (Pulse.code v n).access, release := Pulse.Writes v n, acquire := Pulse.Reads v n, programOrder := Adjacent v n } = issuer v m
  rw [access, writes, reads, adj]
  rfl

include silent in
theorem partAfterFinish (done : v.Finished m) (le : m ≤ n) :
    part v X n = part v X m := by
  have same : Pulse.live v n n = Pulse.live v m m := by
    funext a
    exact propext ((liveAtCut v n a).trans
      ((or_congr (writesAfterFinish done le a) (readsAfterFinish silent done le a)).trans
        (liveAtCut v m a).symm))
  unfold part
  rw [same]

include silent in
theorem tapeAfterFinish (done : v.Finished m) (le : m ≤ n)
    (t : Tape v m (part v X m)) : Tape v n (part v X n) := by
  have same : part v X n = part v X m := partAfterFinish silent done le
  constructor
  · rw [issuerAfterFinish silent done le, same]
    exact t.valid
  · intro a rd
    rw [same]
    exact t.sampled a ((readsAfterFinish silent done le a).mp rd)

include silent in
theorem streamOfFinishedTape (done : v.Finished m) (t : Tape v m (part v X m)) : Stream v X := by
  constructor
  · intro k
    rcases Nat.le_total k m with earlier | later
    · exact (t.atPrefix earlier).valid
    · exact (tapeAfterFinish silent done later t).valid
  · intro c w i l ask
    exact t.sampled (.get c w i l) ⟨readBeforeFinish silent done ask, ask⟩

#assert_proof_axioms readBeforeFinish
#assert_proof_axioms readsAfterFinish
#assert_proof_axioms writesAfterFinish
#assert_proof_axioms issuerAfterFinish
#assert_proof_axioms partAfterFinish
#assert_proof_axioms tapeAfterFinish
#assert_proof_axioms streamOfFinishedTape
#print axioms streamOfFinishedTape

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
