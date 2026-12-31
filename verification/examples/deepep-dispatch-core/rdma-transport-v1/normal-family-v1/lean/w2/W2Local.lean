import W2Stream
import W2CutAcross

/-! The witness carrier may mention future labels. A second trace with
the same finite choices must have the same active records. Locality of
each kind of label is established before erasing dependent indices. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output
open Q1.Progress.Output.Dispatch.W2Cut (common copyAcross lineAcross)
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC.Reuse (Reserved)
open EveningC.SerialCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

variable {B : Launch} {v w : Pair.Trace B} {n : Nat}
    (same : Viability.PairedSame v w n)
    {d c : D} {r : R} {s : S} {t k q j : Nat}

theorem reverse (same : Viability.PairedSame v w n) : Viability.PairedSame w v n :=
  ⟨same.1.symm,fun i h => (same.2 i h).symm⟩

def Issue.across (i : Issue v) (h : i.start < n) : Issue w where
  d := i.d
  r := i.r
  item := i.item
  member := i.member
  locate := i.locate
  action := copyAcross (common same _) i.action h

theorem Ended.lineAt (e : Ended v) (h : e.last < n) :
    Line v e.issue.d e.issue.r n e.issue.item e.time := by
  obtain ⟨_,l⟩ := e.evidence
  exact { l with observed := (e.byTime n).mp h, ended := h }

def Ended.across (cold : v.state 0 = Pair.initial B) (e : Ended v) (h : e.last < n) :
    Ended w where
  issue := e.issue.across same (Nat.lt_trans e.after h)
  time := e.time
  evidence := ⟨n,lineAcross cold same (Nat.le_refl _) (e.lineAt h)⟩

include same
theorem copyReservation (x : Reserved v d n c s q t k) : Reserved w d n c s q t k := by
  have a := common same c
  refine ⟨x.before,?_,x.member,x.ticket⟩
  rw [CreditBridge.Pack,← a.states k (Nat.le_of_lt x.before),← a.states (k+1) x.before]
  exact x.pack

theorem copyAccess {op : ForwardCredit.Use} (x : EveningC.Reuse.Access (v.channel c) d s r q op k)
    (seen : k < n) : EveningC.Reuse.Access (w.channel c) d s r q op k := by
  have eq := ((common same c).events seen d r).symm
  cases x with
  | inspect h => exact .inspect (eq.trans h)
  | copy h => exact .copy (eq.trans h)
  | wait h => exact .wait (eq.trans h)

theorem waitingAcross (i : Issue v) (hit : i.waiting k) (seen : k < n) :
    (i.across same (Nat.lt_trans hit.1 seen)).waiting k :=
  ⟨hit.1,copyAccess same hit.2 seen⟩

omit same
inductive Mode where
  | immediate
  | waited

noncomputable def Mode.policy (m : Mode) (v : Pair.Trace B) : Posting v :=
  match m with
  | .immediate => Posting.now v
  | .waited => Posting.atWait v

theorem clockAtWait (i : Issue v) (ready : (Posting.atWait v).sent i) :
    i.waiting ((Posting.atWait v).tick i) := by
  change ∃ k, i.waiting k at ready
  unfold Posting.atWait
  dsimp only
  rw [dite_eq_left ready]
  exact ready.choose_spec

include same in
theorem depositAcross (m : Mode) (i : Issue v) (yes : (m.policy v).sent i)
    (seen : (m.policy v).tick i < n) :
    let k := i.across same (Nat.lt_of_le_of_lt ((m.policy v).lower _ yes) seen)
    (m.policy w).sent k ∧ (m.policy w).tick k = (m.policy v).tick i := by
  cases m with
  | immediate => exact ⟨trivial,rfl⟩
  | waited =>
    let j := i.across same (Nat.lt_of_le_of_lt ((Posting.atWait v).lower _ yes) seen)
    have hit : j.waiting ((Posting.atWait v).tick i) :=
      waitingAcross same i (clockAtWait i yes) seen
    have active : (Posting.atWait w).sent j := ⟨_,hit⟩
    exact ⟨active,(clockAtWait j active).2.unique hit.2⟩

#assert_proof_axioms Issue.across
#assert_proof_axioms Ended.across
#assert_proof_axioms copyReservation
#assert_proof_axioms copyAccess
#assert_proof_axioms depositAcross
end W2.Stream
