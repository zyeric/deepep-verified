import NWWholeIssuer

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Pulse (Node Reads Writes clock live)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {n : Nat} {a b : Node}

private theorem seenWrite (wa : Writes v n a) : live v n n a :=
  ⟨(writeAt.mp wa).1,.inl wa⟩

private theorem seenRead (ra : Reads v n a) : live v n n a :=
  ⟨(readAt.mp ra).1,.inr ra⟩

private theorem widenCause (h : (part v X n).cause a b) : (visible v X).cause a b :=
  ⟨liveActive h.1,liveActive h.2.1,h.2.2⟩

private theorem widenCoherence (h : (part v X n).coherence a b) : (visible v X).coherence a b :=
  ⟨liveActive h.1,liveActive h.2.1,h.2.2⟩

/-- The full program can restrict to a cut exactly when its RF sources
are retained there. No restriction on the unused fields of X is needed. -/
theorem consistentIffRetained (ok : Consistent (allIssues v) (visible v X)) :
    Consistent (issuer v n) (part v X n) ↔
      ∀ r, Reads v n r → clock (X.readsFrom r) ≤ n := by
  constructor
  · intro cut r rd
    exact (writeAt.mp (Pulse.wr.mp (cut.rfIsWrite (Pulse.rd.mpr rd)))).1
  intro retain
  have taken : ∀ {r}, (issuer v n).access r = .read → (allIssues v).access r = .read :=
    fun h => allRead.mpr (readAt.mp (Pulse.rd.mp h)).2
  have saved : ∀ {a}, (issuer v n).access a = .write → (allIssues v).access a = .write :=
    fun h => allWrite.mpr (writeAt.mp (Pulse.wr.mp h)).2
  constructor
  · intro r rd
    exact Pulse.wr.mpr (writeAt.mpr ⟨retain r (Pulse.rd.mp rd),allWrite.mp (ok.rfIsWrite (taken rd))⟩)
  · intro r rd
    exact ok.rfSameAddress (taken rd)
  · intro r rd
    exact ok.valueAgreement (taken rd)
  · intro a b po
    have large := ok.programOrderCausal (a := a) (b := b)
      ⟨(writeAt.mp po.1).2,(writeAt.mp po.2.1).2,po.2.2.1,po.2.2.2.1,po.2.2.2.2.1⟩
    exact ⟨seenWrite po.1,seenWrite po.2.1,large.2.2⟩
  · intro r rd wr acq loc
    have large := ok.directSyncCausal (taken rd) (writeAt.mp wr).2 (readAt.mp acq).2 loc
    exact ⟨seenWrite wr,seenRead acq,large.2.2⟩
  · intro a b c left right
    exact ⟨left.1,right.2.1,(ok.causeTrans (widenCause left) (widenCause right)).2.2⟩
  · intro a loop
    exact ok.causeIrrefl a (widenCause loop)
  · intro a b co
    obtain ⟨wa,wb,loc⟩ := ok.coherenceTyped (widenCoherence co)
    exact ⟨Pulse.wr.mpr (writeAt.mpr ⟨co.1.1,allWrite.mp wa⟩),
      Pulse.wr.mpr (writeAt.mpr ⟨co.2.1.1,allWrite.mp wb⟩),loc⟩
  · intro a b c left right
    exact ⟨left.1,right.2.1,(ok.coherenceTrans (widenCoherence left) (widenCoherence right)).2.2⟩
  · intro a loop
    exact ok.coherenceIrrefl a (widenCoherence loop)
  · intro a b wa wb loc ne
    have aa := seenWrite (Pulse.wr.mp wa)
    have bb := seenWrite (Pulse.wr.mp wb)
    exact (ok.coherenceTotal (saved wa) (saved wb) loc ne).imp
      (fun edge => ⟨aa,bb,edge.2.2⟩) (fun edge => ⟨bb,aa,edge.2.2⟩)
  · intro a b wa wb loc edge
    have large := ok.causalWritesCoherent (saved wa) (saved wb) loc (widenCause edge)
    exact ⟨edge.1,edge.2.1,large.2.2⟩
  · intro a b wa wb loc init noninit
    have large := ok.initializationCoherent (saved wa) (saved wb) loc init noninit
    exact ⟨seenWrite (Pulse.wr.mp wa),seenWrite (Pulse.wr.mp wb),large.2.2⟩
  · intro a b edge comm
    apply ok.noCommunicationCycle (widenCause edge)
    cases comm with
    | readsFrom rd => exact .readsFrom (taken rd)
    | fromRead rd co => exact .fromRead (taken rd) (widenCoherence co)

#assert_proof_axioms consistentIffRetained
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
