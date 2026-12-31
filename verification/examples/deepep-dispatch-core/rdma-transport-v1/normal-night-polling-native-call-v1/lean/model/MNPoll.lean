import MNFollow
import MNFrontAck
import MNSourceNative
import NWPollUse

/-! Bind the supplied global polling execution. Its frontier can
jump across many cuts, including cuts with no write. The local derived
controller consumes only a single pending strict write per real read. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead)
open Propagation
set_option maxRecDepth 65536
set_option maxHeartbeats 7200000
variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
  {f : Poll.Cursor} {c : D} {w : Word} {l : L} {n i j : Nat}

theorem weakerOrder (ok : Consistent (Poll.issuer v n) X) :
    Consistent (Pulse.code v n) X := by
  refine ⟨ok.rfIsWrite,ok.rfSameAddress,ok.valueAgreement,fun bad => bad.elim,
    ok.directSyncCausal,ok.causeTrans,ok.causeIrrefl,ok.coherenceTyped,ok.coherenceTrans,
    ok.coherenceIrrefl,ok.coherenceTotal,ok.causalWritesCoherent,ok.initializationCoherent,?_⟩
  intro a b edge comm
  apply ok.noCommunicationCycle edge
  cases comm with
  | readsFrom rd => exact .readsFrom rd
  | fromRead rd co => exact .fromRead rd co

theorem leadOf (g : Poll.Frontier v X f) (c w l) :
    Lead (v.channel c) w l (f c w l) := by
  refine ⟨g.past c w l,g.grows c w l,?_⟩
  intro often t
  obtain ⟨k,reach⟩ := g.reaches (c := c) (w := w) (l := l) often t
  exact ⟨k,Q1.Progress.Evening.monotone _ _ reach⟩

theorem receiptOfFrontier (s : Poll.Stream v X) (g : Poll.Frontier v X f)
    (ask : AtRead (v.channel c) i w l)
    (issued : Pulse.Writes v i (.put c w j)) (pos : 0 < j) (seen : j ≤ f c w l i)
    (cut : i < n) : ReceiptAt v n c w l i j (Poll.part v X n) := by
  have written : Pulse.Writes v n (.put c w j) :=
    ⟨Nat.le_trans issued.1 (Nat.le_of_lt cut),issued.2⟩
  refine ⟨cut,ask,written,weakerOrder (s.cuts n),s.samples c w i l ask,?_,?_⟩
  · intro k earlier out
    exact Poll.chronology (s.cuts n) out written rfl earlier
  exact ⟨⟨written.1,.inl written⟩,⟨cut,.inr ⟨cut,ask⟩⟩,
    g.acquire _ _ _ i ask j pos ((Poll.writeAt.mp issued).2) seen⟩

theorem paidOfFrontier (cold : v.state 0 = Pair.initial B)
    (s : Poll.Stream v X) (g : Poll.Frontier v X f) (c w l) :
    Paid v c w l (follow (v.channel c) w l (f c w l)) := by
  have lead := leadOf g c w l
  intro i ask _ _ high
  have pos : 0 < follow (v.channel c) w l (f c w l) i := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq,Run.cut,Native.coldChannel v cold c,Q1.Progress.Evening.Interval.zero] at high
    exact Nat.not_lt_zero _ high
  exact ⟨_,receiptOfFrontier s g ask ⟨lead.cursor.past i,lead.cursor.version i⟩
    pos (lead.limit i) (Nat.lt_succ_self i)⟩

theorem propagationOfFrontier (cold : v.state 0 = Pair.initial B)
    (s : Poll.Stream v X) (g : Poll.Frontier v X f) : LocalPropagation v :=
  fun c w l => ⟨_,(leadOf g c w l).cursor,(leadOf g c w l).served,
    paidOfFrontier cold s g c w l⟩

theorem priorOfStream (cold : v.state 0 = Pair.initial B)
    (s : Poll.Stream v X) (n : Nat) : Writes.Prior v n := by
  apply (Writes.prior_iff cold).mpr
  intro i lt c w l x p lower upper
  rw [← interiorValue p lower upper]
  exact wordSource_iff_seen.mpr (s.history n c i lt w l p.ask)

#assert_proof_axioms weakerOrder
#assert_proof_axioms leadOf
#assert_proof_axioms receiptOfFrontier
#assert_proof_axioms paidOfFrontier
#assert_proof_axioms propagationOfFrontier
#assert_proof_axioms priorOfStream
#print axioms propagationOfFrontier
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
