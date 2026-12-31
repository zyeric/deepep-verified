import NTOpenPaid
import NTOpenEvents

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

/-- Reverse mapping from arbitrary raw copy labels. Uniqueness is for
    the visit with its full row identity. The wait is present exactly
    if its own tick is retained. No wait is required for the read. -/
def TraceReads (v : Pair.Trace B) (k : Nat) (q : Posting t)
    (H : Checks q → (mdl).source.g.E) (Y : Execution (Carrier mdl q) Nat)
    (T : Execution (Carrier mdl q ⊕ Pulse.Node) Nat) :=
  ∀ d c s r j i, Access (v.channel c) d s r j .copy i → i < k →
    ∃ x : Visit t d m,
      EveningC.Identifies x.row c s r j ∧ (∀ y : Visit t d m, EveningC.Identifies y.row c s r j → y=x) ∧
      x.clock.copy=i ∧ x.clock.inspect<i ∧ i<x.clock.wait ∧
      Access (v.channel c) d s r j .metadata x.clock.inspect ∧
      (Occurred v k d c s r j .wait ↔ x.clock.wait < k) ∧
      ∃ ticket : ((Consumer.plan orig d).chan c).T s, ticket.val = j ∧
        ∀ z : ByteIx,
          let e := op d c s (.take r true ticket z)
          let w := op d c s (.put ticket z)
          EveningC.Read (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k))
            T (.inl (.inl e)) (.inl (.inl w)) (Y.readValue (.inl e)) ∧
          (BytePath mdl q H Y x z ↔ z.val < 1576)

theorem readTrace {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y)
    (same : Viability.PairedSame v t n) (le : k ≤ n)
    {T : Execution sumE Nat} (ok : DataCut u fit h done q H k T) :
    TraceReads u fit h done v k q H Y T := by
  intro d c s r j i event0 entered
  have g := whole.call.result.recorded
  obtain ⟨x,key⟩ := visitOfTaken (d:=d) (c:=c) (s:=s) (r:=r) (j:=j) h.cold
    ((EveningC.takenAtDone h.cold done.complete).mpr (presentCopy event0))
  have rawCopy := x.line.path.copy.event
  have rawTest := x.line.path.inspect
  have rawWait := x.line.path.wait
  rw [key.channel,key.sender,key.reader,key.absolute] at rawCopy rawTest rawWait
  have copied := _root_.W2.Stream.copyAccess same event0 (Nat.lt_of_lt_of_le entered le)
  have eq : x.clock.copy = i := (copied.unique (.copy rawCopy)).symm
  subst i
  have start := x.line.path.order.1
  have last := x.line.path.order.2.1
  have wait0 : Access (t.channel c) d s r j .wait x.clock.wait := .wait rawWait
  have earlier := Nat.lt_of_lt_of_le (Nat.lt_trans start entered) le
  refine ⟨x,key,fun _ y => visitOfIdentity y key,rfl,start,last,
    _root_.W2.Stream.copyAccess (_root_.W2.Stream.reverse same) (.inspect rawTest) earlier,?_,?_⟩
  · rw [seenIff same le]
    refine ⟨?_,fun tick => ⟨_,wait0,tick⟩⟩
    rintro ⟨a,seen,lt⟩
    rw [wait0.unique seen]
    exact lt
  obtain ⟨ticket,number,bit,times⟩ := locatedTake u fit h done q x c s r j key
  refine ⟨ticket,number,?_⟩
  intro z e w
  have typed := (present u fit h done q H k d c s r true ticket z).mpr
    ⟨(times z k).mpr entered,bit⟩
  exact ⟨inletRead u fit h done whole.call.result.strength.fixed g ok d c s r ticket z typed,
    bytePath x g z⟩

#assert_proof_axioms readTrace
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
