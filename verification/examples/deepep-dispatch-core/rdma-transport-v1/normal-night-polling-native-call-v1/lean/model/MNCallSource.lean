import MNReads
import EVFreeEnd

/-! The exact strict version in the control summand of the original
mixed execution. A native witness is tied to that timestamp, even
when later stores happen to write the same number. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Birth Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 7200000
variable {B : Launch} {v : Pair.Trace B} {m n i j : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {c : D} {w : Word} {l : L}

def NativeBirth (v : Pair.Trace B) (i : Nat) (c : D) (w : Word) (l : L) (j : Nat) :=
  (j = 0 ∧ (v.channel c).values i w l = 0) ∨
  ∃ t, j = t+1 ∧ t < i ∧ (v.offer t).channel = c ∧
    w.value ((v.channel c).cut t) < (v.channel c).values i w l ∧
    Writes.Commit (v.channel c) t ((v.channel c).values i w l) w

theorem nativeBirth_iff (cold : v.state 0 = Pair.initial B) :
    NativeBirth v i c w l j ↔ Birth (v.channel c) i w l j := by
  constructor
  · rintro (⟨rfl,zero⟩ | ⟨t,rfl,lt,_,lower,payload⟩)
    · exact ⟨Nat.zero_le _,by rw [Run.cut,Native.coldChannel v cold c,
        Q1.Progress.Evening.Interval.zero,zero],fun _ before => (Nat.not_lt_zero _ before).elim⟩
    exact ⟨Nat.succ_le_of_lt lt,payload.after,fun k le =>
      Nat.lt_of_le_of_lt (Q1.Progress.Evening.monotone _ _ (Nat.le_of_lt_succ le)) lower⟩
  intro b
  cases j with
  | zero =>
    have eq := b.value
    rw [Run.cut,Native.coldChannel v cold c,Q1.Progress.Evening.Interval.zero] at eq
    exact .inl ⟨rfl,eq.symm⟩
  | succ t =>
    have before := b.first t (Nat.lt_succ_self t)
    have rise := Nat.lt_of_lt_of_eq before b.value.symm
    refine .inr ⟨t,rfl,b.earlier,?_,before,?_⟩
    · apply Classical.byContradiction
      intro away
      have still : w.value ((v.channel c).cut (t+1)) = w.value ((v.channel c).cut t) :=
        congrArg (fun x : World => w.value (x.cut (B.slice c))) (Pair.isolated (v.step t) c away)
      exact Nat.ne_of_lt rise still.symm
    rw [← b.value]
    exact Writes.strict cold rise


def Hit (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (k i : Nat) (c : D) (w : Word) (l : L) (j : Nat) :=
  EveningC.Read (_root_.W2.Mask.program (WireBridge.code z p H) (WireBridge.slice z p k))
    (_root_.W2.Mask.execution (WireBridge.run z p H Y) (WireBridge.slice z p k))
    (.inr (.get c w i l)) (.inr (.put c w j)) ((v.channel c).values i w l)

/-- The input response is at the raw choice's projected lane. Extra
cuts after completion are included. No arbitrary comparison inherits
the reference source merely from consistency. -/
theorem hit_iff {k : Nat} :
    Hit z p H Y k i c w l j ↔
      i < k ∧ i < m ∧ AtRead (v.channel c) i w l ∧ NativeBirth v i c w l j := by
  rw [Hit,WireBridge.rawReadAt_iff,nativeBirth_iff h.cold, Pulse.source_iff]
  exact ⟨fun x => ⟨x.1,x.2.1.1,x.2.1.2,x.2.2.1⟩,fun x =>
    ⟨x.1,⟨x.2.1,x.2.2.1⟩,x.2.2.2,rfl⟩⟩

def OriginalReads (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) :=
  ∀ c i w l, AtRead (v.channel c) i w l →
    ∃ j, NativeBirth v i c w l j ∧ j ≤ i ∧ i < m ∧
      (∀ t, NativeBirth v i c w l t → t = j) ∧
      ∀ k t, Hit z p H Y k i c w l t ↔ i < k ∧ t = j

theorem originalReads (progress : ProgressTo v m) : OriginalReads z p H Y := by
  intro c i w l ask
  have earlier : i < m := by
    apply Nat.lt_of_not_ge
    intro after
    have no := (progress.quiet i after c ((v.channel c).site i) l).2
    have bad := no.symm.trans ask
    contradiction
  obtain ⟨t,b⟩ := (h.words c i earlier w l ask).birth
  have fromNative := (nativeBirth_iff h.cold).mpr b
  have unique : ∀ q, NativeBirth v i c w l q → q = t :=
    fun _ hq => ((nativeBirth_iff h.cold).mp hq).unique b
  refine ⟨t,fromNative,b.earlier,earlier,unique,?_⟩
  intro k q
  rw [hit_iff]
  exact ⟨fun x => ⟨x.1,unique _ x.2.2.2⟩,
    fun x => ⟨x.1,earlier,ask,x.2.symm ▸ fromNative⟩⟩

#assert_proof_axioms nativeBirth_iff
#assert_proof_axioms hit_iff
#assert_proof_axioms originalReads
#print axioms originalReads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
