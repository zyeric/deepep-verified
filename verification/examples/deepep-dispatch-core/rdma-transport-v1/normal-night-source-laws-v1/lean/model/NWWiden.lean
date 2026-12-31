import NWWholeIssuer

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole

open CommVerify.EventGraph (Execution Consistent)
open Pulse (Node Reads Writes clock)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {n : Nat} {a b : Node}

private theorem readOn (rd : (allIssues v).access a = .read) (le : clock a ≤ n) :
    (issuer v n).access a = .read :=
  Pulse.rd.mpr (readAt.mpr ⟨le,allRead.mp rd⟩)

private theorem writeOn (wr : (allIssues v).access a = .write) (le : clock a ≤ n) :
    (issuer v n).access a = .write :=
  Pulse.wr.mpr (writeAt.mpr ⟨le,allWrite.mp wr⟩)

private theorem writeWhole (wr : (issuer v n).access a = .write) :
    (allIssues v).access a = .write :=
  allWrite.mpr (writeAt.mp (Pulse.wr.mp wr)).2

private theorem causeOn (e : (visible v X).cause a b)
    (ha : clock a ≤ n) (hb : clock b ≤ n) : (part v X n).cause a b :=
  ⟨activeLive e.1 ha,activeLive e.2.1 hb,e.2.2⟩

private theorem coherenceOn (e : (visible v X).coherence a b)
    (ha : clock a ≤ n) (hb : clock b ≤ n) : (part v X n).coherence a b :=
  ⟨activeLive e.1 ha,activeLive e.2.1 hb,e.2.2⟩

private theorem causeWhole (e : (part v X n).cause a b) : (visible v X).cause a b :=
  ⟨liveActive e.1,liveActive e.2.1,e.2.2⟩

private theorem coherenceWhole (e : (part v X n).coherence a b) :
    (visible v X).coherence a b :=
  ⟨liveActive e.1,liveActive e.2.1,e.2.2⟩

/-- Every field is checked at one shared cut containing its finite set of
events, including the RF witness of a reverse from-read edge. -/
theorem ofCofinal
    (checks : ∀ n, ∃ k, n ≤ k ∧ Consistent (issuer v k) (part v X k)) :
    Consistent (allIssues v) (visible v X) := by
  have two (a b : Node) :
      ∃ k, clock a ≤ k ∧ clock b ≤ k ∧ Consistent (issuer v k) (part v X k) := by
    obtain ⟨k,le,ok⟩ := checks (max (clock a) (clock b))
    exact ⟨k,Nat.le_trans (Nat.le_max_left _ _) le,
      Nat.le_trans (Nat.le_max_right _ _) le,ok⟩
  have three (a b c : Node) :
      ∃ k, clock a ≤ k ∧ clock b ≤ k ∧ clock c ≤ k ∧
        Consistent (issuer v k) (part v X k) := by
    obtain ⟨k,le,ok⟩ := checks (max (clock a) (max (clock b) (clock c)))
    have tail := Nat.le_trans (Nat.le_max_right (clock a) (max (clock b) (clock c))) le
    exact ⟨k,Nat.le_trans (Nat.le_max_left _ _) le,
      Nat.le_trans (Nat.le_max_left _ _) tail,Nat.le_trans (Nat.le_max_right _ _) tail,ok⟩
  constructor
  · intro r rd
    obtain ⟨k,le,ok⟩ := checks (clock r)
    exact writeWhole (ok.rfIsWrite (readOn rd le))
  · intro r rd
    obtain ⟨k,le,ok⟩ := checks (clock r)
    exact ok.rfSameAddress (readOn rd le)
  · intro r rd
    obtain ⟨k,le,ok⟩ := checks (clock r)
    exact ok.valueAgreement (readOn rd le)
  · intro a b po
    obtain ⟨wa,wb,loc,pos,earlier⟩ := po
    obtain ⟨k,ha,hb,ok⟩ := two a b
    exact causeWhole (issued ok (writeAt.mpr ⟨ha,wa⟩) (writeAt.mpr ⟨hb,wb⟩)
      loc pos earlier)
  · intro r rd wr acq loc
    obtain ⟨k,hs,hr,ok⟩ := two (X.readsFrom r) r
    have release : Writes v k (X.readsFrom r) := writeAt.mpr ⟨hs,wr⟩
    have acquire : Reads v k r := readAt.mpr ⟨hr,acq⟩
    exact causeWhole (ok.directSyncCausal (readOn rd hr) release acquire loc)
  · intro a b c left right
    obtain ⟨k,ha,hb,hc,ok⟩ := three a b c
    exact causeWhole (ok.causeTrans (causeOn left ha hb) (causeOn right hb hc))
  · intro a edge
    obtain ⟨k,le,ok⟩ := checks (clock a)
    exact ok.causeIrrefl a (causeOn edge le le)
  · intro a b co
    obtain ⟨k,ha,hb,ok⟩ := two a b
    obtain ⟨wa,wb,loc⟩ := ok.coherenceTyped (coherenceOn co ha hb)
    exact ⟨writeWhole wa,writeWhole wb,loc⟩
  · intro a b c left right
    obtain ⟨k,ha,hb,hc,ok⟩ := three a b c
    exact coherenceWhole (ok.coherenceTrans (coherenceOn left ha hb) (coherenceOn right hb hc))
  · intro a co
    obtain ⟨k,le,ok⟩ := checks (clock a)
    exact ok.coherenceIrrefl a (coherenceOn co le le)
  · intro a b wa wb loc ne
    obtain ⟨k,ha,hb,ok⟩ := two a b
    exact (ok.coherenceTotal (writeOn wa ha) (writeOn wb hb) loc ne).imp
      (fun forward => coherenceWhole forward) (fun backward => coherenceWhole backward)
  · intro a b wa wb loc edge
    obtain ⟨k,ha,hb,ok⟩ := two a b
    exact coherenceWhole (ok.causalWritesCoherent (writeOn wa ha) (writeOn wb hb)
      loc (causeOn edge ha hb))
  · intro a b wa wb loc initial later
    obtain ⟨k,ha,hb,ok⟩ := two a b
    exact coherenceWhole (ok.initializationCoherent (writeOn wa ha) (writeOn wb hb)
      loc initial later)
  · intro a b edge back
    obtain ⟨k,hs,hb,ha,ok⟩ := three (X.readsFrom b) b a
    apply ok.noCommunicationCycle (causeOn edge ha hb)
    cases back with
    | readsFrom rd => exact .readsFrom (readOn rd ha)
    | fromRead rd co => exact .fromRead (readOn rd hb) (coherenceOn co hs ha)

#assert_proof_axioms ofCofinal

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
