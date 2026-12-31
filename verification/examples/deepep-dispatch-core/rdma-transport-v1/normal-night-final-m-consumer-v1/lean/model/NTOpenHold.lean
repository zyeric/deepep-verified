import NTOpenClock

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

/-- Old uses are characterized on the original stream. The right end
    of the interval is exclusive. The route bit decides both the copy
    and the full wait. Metadata is required even on a miss. -/
def Drained (v : Pair.Trace B) (k : Nat) (d c s : D) (r : Reader)
    (old report : Nat) :=
  ∀ kind : ForwardCredit.Use,
    (Occurred v k d c s r old kind ↔
      ForwardCredit.Need (CreditBridge.spec (B.slice c) c d s) r old kind) ∧
    ∀ a, Access (v.channel c) d s r old kind a → a < k → a < report

theorem drain (same : Viability.PairedSame v t n) (le : k ≤ n)
    {old send land tick close report : Nat}
    (row : Native.Sequence (t.channel c) d s r old m send land tick close report)
    (earlier : report < k) : Drained v k d c s r old report := by
  intro kind
  rw [seenIff same le]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨a,g,_⟩
    exact g.demand row c
  · intro needed
    obtain ⟨a,_,hi,actual,_⟩ := (EveningC.Reuse.needed row c kind).mp needed
    exact ⟨a,.canonical actual,Nat.lt_trans hi earlier⟩
  intro a actual earlier'
  have action := _root_.W2.Stream.copyAccess same actual (Nat.lt_of_lt_of_le earlier' le)
  exact (action.beforeReport row).2.2.2.1

/-- The visit and the raw copy time are pinned, including the case
    where the reader was selected after an unfinished prefix. -/
theorem copier (same : Viability.PairedSame v t n) (le : k ≤ n)
    (q : Posting t) (i : ((Consumer.plan orig d).chan c).T s)
    (hit : Occurred v k d c s r i.val .copy) :
    ∃ x : Visit t d m, EveningC.Identifies x.row c s r i.val ∧ x.clock.copy < k ∧
      Access (v.channel c) d s r i.val .copy x.clock.copy := by
  obtain ⟨a,actual,earlier⟩ := hit
  have seen := _root_.W2.Stream.copyAccess same actual (Nat.lt_of_lt_of_le earlier le)
  have test : ((B.slice c).cfg d r).routed s i.val = true := by
    cases seen with
    | copy e => exact (copyStep e).1
  obtain ⟨x,key,_⟩ := copyOfBit u fit h done q d c s r i
    (((ticketBit u fit h done d c s i).2.1 r).trans test)
  have action := x.line.path.copy.event
  rw [key.channel,key.sender,key.reader,key.absolute] at action
  have eq : a = x.clock.copy := seen.unique (.copy action)
  subst a
  exact ⟨x,key,earlier,actual⟩

/-- Strict order exposes the boundary at which every prior lane must
    have finished, without assuming a global completion at k. -/
def Cleared (v : Pair.Trace B) (k : Nat) (d c s : D) (r : Reader) (old new : Nat) :=
  ∃ issue applied sample pack copy token amount,
    issue < applied ∧ applied < sample ∧ sample ≤ pack ∧ pack < copy ∧ copy < k ∧
    Access (v.channel c) d s r new .copy copy ∧
    ReuseAt v d c s new token issue applied sample pack amount ∧
    ∀ lane : Reader, ∃ report vote, report < vote ∧ vote < issue ∧
      VoteAt v d c s lane old report vote amount ∧
      Drained v k d c s lane old report

theorem cleared {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y)
    (same : Viability.PairedSame v t n) (le : k ≤ n)
    (i : ((Consumer.plan orig d).chan c).T s)
    (hit : Occurred v k d c s r i.val .copy)
    (lt : j < i.val) (slot : j % 4 = i.val % 4) :
    Cleared v k d c s r j i.val := by
  have large : 4 ≤ i.val := by omega
  obtain ⟨x,key,before,raw⟩ := copier u fit h done same le q i hit
  obtain ⟨y,token,send,land,check,stop,reported,pack,issue,applied,sample,req,amt,proof⟩ :=
    whole.credit.grants d c s i.val (ticketBit u fit h done d c s i).1 large
  obtain ⟨ia,at0,tp,_⟩ := proof.wire.original.clocks
  have eq := (proof.rows r x key).2.1
  obtain ⟨ab,bc,cd,de,ef,fg,_⟩ := x.line.ordered
  have last : pack < x.clock.copy := eq ▸
    (show x.clock.pack < x.clock.copy from
      Nat.lt_trans ab (Nat.lt_trans bc (Nat.lt_trans cd (Nat.lt_trans de (Nat.lt_trans ef fg)))))
  have time := Nat.lt_of_lt_of_le (Nat.lt_trans last before) le
  have receipt := reuseAt same proof.wire.origin proof.bill.ticket.2.1.reserved time
  refine ⟨issue,applied,sample,pack,_,token,amt,ia,at0,tp,last,before,raw,receipt,?_⟩
  obtain ⟨_,_,_,_,_,_,_,lanes⟩ := proof.wire.all j lt slot
  intro lane
  obtain ⟨_,_,report,vote,_,history,_⟩ := lanes lane
  obtain ⟨_,_,_,rv,vi,_⟩ := history.clocks
  have early : report < k := Nat.lt_trans rv (Nat.lt_trans vi
    (Nat.lt_trans ia (Nat.lt_trans at0 (Nat.lt_of_le_of_lt tp (Nat.lt_trans last before)))))
  have paidAt := Nat.lt_trans vi (Nat.lt_trans ia (Nat.lt_trans at0 (Nat.lt_of_le_of_lt tp time)))
  exact ⟨report,vote,rv,vi,voteAt same history.ballot paidAt,
    drain same le history.record.actual.path early⟩

#assert_proof_axioms drain
#assert_proof_axioms copier
#assert_proof_axioms cleared
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
