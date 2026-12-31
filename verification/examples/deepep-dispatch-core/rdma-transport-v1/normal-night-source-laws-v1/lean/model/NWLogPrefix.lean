import NWLog

/-! Consistency of selected cuts of one polling execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll

open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Backed)
open Pulse (Node Reads Writes clock live source)
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
  {n k : Nat} {a b : Node}

private theorem readLater (le : n ≤ k) (h : Reads v n a) : Reads v k a :=
  readAt.mpr ⟨Nat.le_trans (readAt.mp h).1 le, (readAt.mp h).2⟩

private theorem writeLater (le : n ≤ k) (h : Writes v n a) : Writes v k a :=
  writeAt.mpr ⟨Nat.le_trans (writeAt.mp h).1 le, (writeAt.mp h).2⟩

private theorem writeLive (h : Writes v n a) : live v n n a :=
  ⟨(writeAt.mp h).1, .inl h⟩

private theorem readLive (h : Reads v n a) : live v n n a :=
  ⟨(readAt.mp h).1, .inr h⟩

private theorem liveLater (le : n ≤ k) (h : live v n n a) : live v k k a :=
  ⟨Nat.le_trans h.1 le, h.2.imp (writeLater le) (readLater le)⟩

private theorem adjacentLater (le : n ≤ k) (h : Adjacent v n a b) :
    Adjacent v k a b := by
  obtain ⟨wa, wb, loc, pos, step, gap⟩ := h
  refine ⟨writeLater le wa, writeLater le wb, loc, pos, step, ?_⟩
  rintro ⟨m, wm, addr, lo, hi⟩
  have limit : clock m ≤ n := Nat.le_trans (Nat.le_of_lt hi) (writeAt.mp wb).1
  exact gap ⟨m, writeAt.mpr ⟨limit, (writeAt.mp wm).2⟩, addr, lo, hi⟩

/-- Given a valid larger cut of the same graph, retention of the source of
each early load is the exact extra condition for consistency of the prefix. -/
theorem consistentAtPrefix_iff (le : n ≤ k)
    (ok : Consistent (issuer v k) (part v X k)) :
    Consistent (issuer v n) (part v X n) ↔
      (∀ r, Reads v n r → Writes v n (X.readsFrom r)) := by
  constructor
  · intro check r read
    exact Pulse.wr.mp (check.rfIsWrite (Pulse.rd.mpr read))
  intro retained
  constructor
  · intro r rd
    exact Pulse.wr.mpr (retained r (Pulse.rd.mp rd))
  · intro r rd
    exact ok.rfSameAddress (Pulse.rd.mpr (readLater le (Pulse.rd.mp rd)))
  · intro r rd
    exact ok.valueAgreement (Pulse.rd.mpr (readLater le (Pulse.rd.mp rd)))
  · intro a b po
    have later := ok.programOrderCausal (adjacentLater le po)
    exact ⟨writeLive po.1, writeLive po.2.1, later.2.2⟩
  · intro r rd wr acq loc
    have later := ok.directSyncCausal (Pulse.rd.mpr (readLater le (Pulse.rd.mp rd)))
      (writeLater le wr) (readLater le acq) loc
    exact ⟨writeLive wr, readLive acq, later.2.2⟩
  · intro a b c left right
    have later := ok.causeTrans ⟨liveLater le left.1, liveLater le left.2.1, left.2.2⟩
      ⟨liveLater le right.1, liveLater le right.2.1, right.2.2⟩
    exact ⟨left.1, right.2.1, later.2.2⟩
  · intro a edge
    exact ok.causeIrrefl a ⟨liveLater le edge.1, liveLater le edge.2.1, edge.2.2⟩
  · intro a b co
    obtain ⟨wa, wb, loc⟩ :=
      ok.coherenceTyped ⟨liveLater le co.1, liveLater le co.2.1, co.2.2⟩
    exact ⟨Pulse.wr.mpr (writeAt.mpr ⟨co.1.1, (writeAt.mp (Pulse.wr.mp wa)).2⟩),
      Pulse.wr.mpr (writeAt.mpr ⟨co.2.1.1, (writeAt.mp (Pulse.wr.mp wb)).2⟩), loc⟩
  · intro a b c left right
    have later := ok.coherenceTrans ⟨liveLater le left.1, liveLater le left.2.1, left.2.2⟩
      ⟨liveLater le right.1, liveLater le right.2.1, right.2.2⟩
    exact ⟨left.1, right.2.1, later.2.2⟩
  · intro a co
    exact ok.coherenceIrrefl a ⟨liveLater le co.1, liveLater le co.2.1, co.2.2⟩
  · intro a b wa wb loc ne
    have aa := Pulse.wr.mp wa
    have bb := Pulse.wr.mp wb
    exact (ok.coherenceTotal (Pulse.wr.mpr (writeLater le aa))
      (Pulse.wr.mpr (writeLater le bb)) loc ne).imp
      (fun edge => ⟨writeLive aa, writeLive bb, edge.2.2⟩)
      (fun edge => ⟨writeLive bb, writeLive aa, edge.2.2⟩)
  · intro a b wa wb loc edge
    have later := ok.causalWritesCoherent (Pulse.wr.mpr (writeLater le (Pulse.wr.mp wa)))
      (Pulse.wr.mpr (writeLater le (Pulse.wr.mp wb))) loc
      ⟨liveLater le edge.1, liveLater le edge.2.1, edge.2.2⟩
    exact ⟨edge.1, edge.2.1, later.2.2⟩
  · intro a b wa wb loc init noninit
    have aa := Pulse.wr.mp wa
    have bb := Pulse.wr.mp wb
    have later := ok.initializationCoherent (Pulse.wr.mpr (writeLater le aa))
      (Pulse.wr.mpr (writeLater le bb)) loc init noninit
    exact ⟨writeLive aa, writeLive bb, later.2.2⟩
  · intro a b edge comm
    apply ok.noCommunicationCycle ⟨liveLater le edge.1, liveLater le edge.2.1, edge.2.2⟩
    cases comm with
    | readsFrom rd => exact .readsFrom (Pulse.rd.mpr (readLater le (Pulse.rd.mp rd)))
    | fromRead rd co =>
      exact .fromRead (Pulse.rd.mpr (readLater le (Pulse.rd.mp rd)))
        ⟨liveLater le co.1, liveLater le co.2.1, co.2.2⟩

/-- A checked tape certifies any shorter tape of the original execution. -/
theorem Tape.atPrefix (le : n ≤ k) (t : Tape v k (part v X k)) :
    Tape v n (part v X n) := by
  have hist : Backed v n := by
    intro c i hi w l ask
    exact t.history c i (Nat.lt_of_lt_of_le hi le) w l ask
  refine ⟨(consistentAtPrefix_iff le t.valid).mpr ?_, ?_⟩
  · intro r read
    have rf : X.readsFrom r = source v r := (t.synchronizes (readLater le read)).1
    rw [rf]
    exact (Pulse.backed hist read).1
  · intro r read
    exact t.sampled r (readLater le read)

/-- Sampling and checking cuts cofinally is equivalent to supplying a
stream on the same fixed trace and execution. -/
theorem stream_iff_cofinalTape :
    Stream v X ↔ ∀ n, ∃ k, n ≤ k ∧ Tape v k (part v X k) := by
  constructor
  · intro s n
    exact ⟨n, Nat.le_refl _, s.tape n⟩
  · intro h
    have tapes : ∀ n, Tape v n (part v X n) := by
      intro n
      obtain ⟨k, le, t⟩ := h n
      exact t.atPrefix le
    refine ⟨fun n => (tapes n).valid, ?_⟩
    intro c w i l ask
    exact (tapes (i + 1)).sampled (.get c w i l) ⟨Nat.lt_succ_self _, ask⟩

#assert_proof_axioms consistentAtPrefix_iff
#assert_proof_axioms Tape.atPrefix
#assert_proof_axioms stream_iff_cofinalTape
#print axioms stream_iff_cofinalTape

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
