import NTCopy
import NTIngressAccess
import DLagFuture
import EVDomain
import W2Local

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

/-- The left-hand access log uses the original trace only. In
    particular, an inspection may have happened without a copy. -/
def Occurred (v : Pair.Trace B) (k : Nat) (d c s : D) (r : Reader)
    (j : Nat) (kind : ForwardCredit.Use) :=
  ∃ i, Access (v.channel c) d s r j kind i ∧ i < k

theorem seenIff (same : Viability.PairedSame v t n) (le : k ≤ n)
    (kind : ForwardCredit.Use) :
    Occurred v k d c s r j kind ↔ Occurred t k d c s r j kind := by
  constructor
  · rintro ⟨a,hit,lt⟩
    exact ⟨a,_root_.W2.Stream.copyAccess same hit (Nat.lt_of_lt_of_le lt le),lt⟩
  rintro ⟨a,hit,lt⟩
  exact ⟨a,_root_.W2.Stream.copyAccess (_root_.W2.Stream.reverse same) hit (Nat.lt_of_lt_of_le lt le),lt⟩

theorem finishes (cold : v.state 0 = Pair.initial B) (init : t.state 0 = Pair.initial B)
    (same : Viability.PairedSame v t n) (le : k ≤ n) :
    t.Finished k ↔ v.Finished k := by
  have atK := WireLog.stateAcross same le
  exact ⟨DispatchNegative.Lag.transferFinish cold atK.symm,
    DispatchNegative.Lag.transferFinish init atK⟩

theorem inspectTime (g : Access (t.channel c) d s r j .metadata i)
    {x : Checks q} (name : CheckKey x d c s r j) :
    Live mdl q k (.inr x) ↔ i < k := by
  obtain ⟨a,seen,label⟩ := name
  have equal := seen.unique g
  subst a
  let y : Checks q := ⟨checkMask q d c s r j i,d,c,s,r,j,i,g,rfl⟩
  have eq : x = y := Subtype.ext label
  subst x
  exact checkTime (p:=q) u h.cold _root_.W2.Stream.Issue.start g k

theorem inspectIff (same : Viability.PairedSame v t n) (le : k ≤ n)
    {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (g : Join.Recorded mdl q H Y) :
    Occurred v k d c s r j .metadata ↔ ∃ x : Checks q, CheckKey x d c s r j ∧
      (maskP (prog H) (dates k)).access (.inl (.inr x))=.read := by
  rw [seenIff same le]
  constructor
  · rintro ⟨a,seen,tick⟩
    let x : Checks q := ⟨checkMask q d c s r j a,d,c,s,r,j,a,seen,rfl⟩
    have key : CheckKey x d c s r j := ⟨a,seen,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,row,_⟩ := g.checks x
    exact ⟨x,key,_root_.W2.Mask.rd.mpr
      ⟨(inspectTime u fit h done seen key).mpr tick,row.joined.read⟩⟩
  rintro ⟨x,key,read⟩
  obtain ⟨a,seen,eq⟩ := key
  exact ⟨a,seen,(inspectTime u fit h done (q:=q) (x:=x) seen ⟨a,seen,eq⟩).mp
    (_root_.W2.Mask.rd.mp read).1⟩

theorem copyIff (same : Viability.PairedSame v t n) (le : k ≤ n)
    {H : Checks q → (mdl).source.g.E} (d c s : D) (r : Reader)
    (i : ((Consumer.plan orig d).chan c).T s) (b : ByteIx) :
    (maskP (prog H) (dates k)).access (.inl (.inl (op d c s (.take r true i b))))=.read ↔
      Occurred v k d c s r i.val .copy := by
  rw [seenIff same le]
  have typed := present u fit h done q H k d c s r true i b
  have link (on0 : ((Consumer.plan orig d).chan c).needed r s i b true) :
      Live mdl q k (.inl (op d c s (.take r true i b))) ↔ Occurred t k d c s r i.val .copy := by
    obtain ⟨x,key,times⟩ := copyOfBit u fit h done q d c s r i on0
    have actual : Access (t.channel c) d s r i.val .copy x.clock.copy := by
      have action := x.line.path.copy.event
      rw [key.channel,key.sender,key.reader,key.absolute] at action
      exact .copy action
    refine (times b k).trans ⟨fun tick => ⟨_,actual,tick⟩,?_⟩
    rintro ⟨a,seen,tick⟩
    rw [actual.unique seen]
    exact tick
  refine typed.trans ⟨fun h0 => (link h0.2).mp h0.1,?_⟩
  intro hit
  have test : ((B.slice c).cfg d r).routed s i.val = true := by
    obtain ⟨a,seen,_⟩ := hit
    cases seen with
    | copy e => exact (copyStep e).1
  have active : ((Consumer.plan orig d).chan c).needed r s i b true :=
    ((ticketBit u fit h done d c s i).2.1 r).trans test
  exact ⟨(link active).mpr hit,active⟩

#assert_proof_axioms seenIff
#assert_proof_axioms finishes
#assert_proof_axioms inspectTime
#assert_proof_axioms inspectIff
#assert_proof_axioms copyIff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
