import NTOpenTable
import AHStableVotes

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open EveningC.Reuse (Access)
set_option maxRecDepth 65536
set_option maxHeartbeats 320000

variable {B : Launch} {v t : Pair.Trace B} {n m k : Nat}
  {d c s : D} {r : Reader} {j i : Nat} {q : Posting t} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "mdl" => W2.Rise.model u fit h done
local notation "orig" => channels u h done fit
local notation "op" => IngressLabel.event u fit h done
local notation "sumE" => Carrier mdl q ⊕ Pulse.Node
local notation "dates" => WireBridge.slice mdl q
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "prog" J:arg => WireBridge.code mdl q J

open N9.CoordinatorWindow.Projected (activeLane)

/-- Inspectable on v itself. The report crosses old and the scan
    supports the same amount as the issue, application and request.
    A range vote includes the native retired-reader case. -/
def VoteAt (v : Pair.Trace B) (d c s : D) (lane : Reader)
    (old report vote amount : Nat) :=
  Extra.Fifo.Cross (Extra.Fifo.report (v.channel c) d s lane) report old ∧
  CreditBridge.RangeVote (v.channel c) d s lane vote amount

structure ReuseAt (v : Pair.Trace B) (d c s : D)
    (ticket token issue applied sample pack amount : Nat) : Prop where
  grant : Extra.Fifo.At (Extra.Fifo.issued (v.channel c) d s) issue amount
  received : Extra.Fifo.At (Extra.Fifo.applied (v.channel c) d s) applied amount
  asked : Evening.AtRead (v.channel c) sample (.credit d s) (activeLane d)
  value : amount = (v.channel c).values sample (.credit d s) (activeLane d)
  packed : CreditBridge.Pack (v.channel c) s token pack
  selected : token ∈ (B.slice c).tokens d s
  indexed : (B.slice c).ticket d s token = ticket

theorem reuseAt (same : Viability.PairedSame v t n)
    {ticket token issue applied sample pack amount : Nat}
    (grant : CreditBirth t c d s token pack issue applied sample amount)
    (slot : EveningC.Reuse.Reserved t d m c s ticket token pack)
    (early : pack < n) :
    ReuseAt v d c s ticket token issue applied sample pack amount := by
  have hist := (same.channel c).symm
  obtain ⟨ia,ar,rp⟩ := grant.clock
  have asked := Nat.lt_of_le_of_lt rp early
  have delivered := Nat.lt_trans ar asked
  refine ⟨hist.raised (Nat.lt_trans ia delivered) grant.grant.issue,?_,?_,?_,?_,slot.member,slot.ticket⟩
  · simp only [Extra.Fifo.At,Extra.Fifo.applied,← hist.state (Nat.le_of_lt delivered),← hist.state delivered]
    exact grant.grant.amount
  · rw [Evening.AtRead,← hist.state (Nat.le_of_lt asked),← hist.site asked]
    exact grant.asked
  · rw [← hist.values asked]
    exact grant.amountValue
  rw [CreditBridge.Pack,← hist.state (Nat.le_of_lt early),← hist.state early]
  exact slot.pack

theorem voteAt (same : Viability.PairedSame v t n)
    {old report vote issue amount send land tick close : Nat}
    (ballot : Native.Joint.Ballot (t.channel c) d s r old amount issue send land tick close report vote)
    (early : vote < n) : VoteAt v d c s r old report vote amount := by
  have hist := (same.channel c).symm
  have put := Nat.lt_trans ballot.decision.1 early
  refine ⟨?_,hist.vote early ballot.vote⟩
  simp only [Extra.Fifo.Cross,Extra.Fifo.report,Run.cut,← hist.state (Nat.le_of_lt put),← hist.state put]
  exact ballot.path.done

#assert_proof_axioms reuseAt
#assert_proof_axioms voteAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
