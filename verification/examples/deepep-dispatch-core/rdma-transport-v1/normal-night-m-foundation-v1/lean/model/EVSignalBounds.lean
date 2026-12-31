import EVWireHistory
import EVWireNeed

/-! Signals do suffice for a lower bound with prefix-stable write
orders. Prefix-closed causality gives an upper bound on version times.
When the recorded write is the latest live one these meet exactly. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Pulse (Node Writes Reads)
open Definite (Signals)
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {T : Execution (Carrier z p ⊕ Node) Nat}
    {r : Node}

local notation "cutP" => _root_.W2.Mask.program (code z p H) (slice z p k)

private theorem strict {a b : Node} (co : (Pulse.run v n).coherence a b) :
    Pulse.number v a < Pulse.number v b := by
  obtain ⟨left,right,loc,lt⟩ := co
  cases a with
  | get => exact False.elim left
  | put c w i =>
    cases b with
    | get => exact False.elim right
    | put d u j =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj loc
      exact right.2 i lt

theorem actualVersion (ok : Consistent cutP T)
    (rd : Reads v n r) (seen : Pulse.clock r ≤ k) :
    ∃ w, T.readsFrom (.inr r) = .inr w ∧ Pulse.live v n k w ∧
      Writes v n w ∧ Pulse.key w = Pulse.key r ∧
      T.readValue (.inr r) = Pulse.number v w ∧ T.cause (.inr w) (.inr r) := by
  have live : Pulse.live v n k r := ⟨seen,.inr rd⟩
  have read : (cutP).access (.inr r) = .read := _root_.W2.Mask.rd.mpr ⟨live,Pulse.rd.mpr rd⟩
  have typed := ok.rfIsWrite read
  have loc := ok.rfSameAddress read
  have val := ok.valueAgreement read
  cases eq : T.readsFrom (.inr r) with
  | inl a =>
    rw [eq] at loc
    cases loc
  | inr w =>
    rw [eq] at typed loc val
    have key : Pulse.key w = Pulse.key r := Sum.inr.inj loc
    obtain ⟨active,wr⟩ := _root_.W2.Mask.wr.mp typed
    have hit : Writes v n w := Pulse.wr.mp wr
    have rel : (cutP).release (.inr w) := ⟨active,hit⟩
    have scope : (cutP).scopeCompatible (.inr w) (.inr r) := ⟨active,live,key⟩
    refine ⟨w,rfl,active,hit,key,val,?_⟩
    rw [← eq] at rel scope ⊢
    exact ok.directSyncCausal read rel ⟨live,rd⟩ scope

theorem fromSignal (ok : Consistent cutP T) (stable : Stable v n k T)
    (signals : Signals v n k T) (rd : Reads v n r) (seen : Pulse.clock r ≤ k) :
    T.readsFrom (.inr r) = .inr (Pulse.source v r) ∨
      ∃ w, T.readsFrom (.inr r) = .inr w ∧ Pulse.live v n k w ∧ Writes v n w ∧
        Pulse.key w = Pulse.key r ∧ T.cause (.inr w) (.inr r) ∧
        Pulse.clock (Pulse.source v r) < Pulse.clock w ∧ Pulse.number v r < T.readValue (.inr r) := by
  obtain ⟨w,rf,active,write,loc,val,before⟩ := actualVersion ok rd seen
  have live : Pulse.live v n k r := ⟨seen,.inr rd⟩
  have read : (cutP).access (.inr r) = .read := _root_.W2.Mask.rd.mpr ⟨live,Pulse.rd.mpr rd⟩
  have prev := Pulse.atCut h.words k r live (Pulse.rd.mpr rd)
  obtain ⟨wr,addr,number,_⟩ := Pulse.backed h.words rd
  have first : (cutP).access (.inr (Pulse.source v r)) = .write :=
    _root_.W2.Mask.wr.mpr ⟨prev,Pulse.wr.mpr wr⟩
  have same : (cutP).address (.inr (Pulse.source v r)) = (cutP).address (T.readsFrom (.inr r)) :=
    (show (cutP).address (.inr (Pulse.source v r)) = (cutP).address (.inr r)
      from congrArg Sum.inr addr).trans (ok.rfSameAddress read).symm
  by_cases eq : T.readsFrom (.inr r) = .inr (Pulse.source v r)
  · exact .inl eq
  have co := (ok.coherenceTotal first (ok.rfIsWrite read) same (Ne.symm eq)).resolve_right
    (ok.noOlderSource read (signals r rd seen))
  rw [rf] at co
  have ordered := ((stable_iff ok).mp stable _ _).mp co
  refine .inr ⟨w,rf,active,write,loc,before,ordered.2.2.2.2.2,?_⟩
  rw [number,val]
  exact strict ordered.2.2

theorem bounded_iff (ok : Consistent cutP T) (stable : Stable v n k T) :
    Observed v n k T ↔ Signals v n k T ∧
      ∀ r, Reads v n r → Pulse.clock r ≤ k → T.readValue (.inr r) ≤ Pulse.number v r := by
  constructor
  · exact fun obs => ⟨Definite.seenSignals ok obs,
      fun r rd k0 => Nat.le_of_eq (obs r rd k0)⟩
  rintro ⟨sig,upper⟩ r rd seen
  rcases fromSignal ok stable sig rd seen with rf|⟨_,_,_,_,_,_,_,larger⟩
  · have read : (cutP).access (.inr r) = .read :=
      _root_.W2.Mask.rd.mpr ⟨⟨seen,.inr rd⟩,Pulse.rd.mpr rd⟩
    have eq := ok.valueAgreement read
    rw [rf] at eq
    exact eq.trans (Pulse.backed h.words rd).2.2.1.symm
  exact False.elim (Nat.not_lt_of_ge (upper _ rd seen) larger)

theorem lastVisible (ok : Consistent cutP T) (stable : Stable v n k T) (signals : Signals v n k T)
    (past : ∀ i, i ≤ k → _root_.W2.Mask.Past T (slice z p i))
    (rd : Reads v n r) (seen : Pulse.clock r ≤ k)
    (last : ∀ w, Writes v n w → Pulse.key w = Pulse.key r →
      Pulse.clock w ≤ Pulse.clock r → Pulse.clock w ≤ Pulse.clock (Pulse.source v r)) :
    T.readsFrom (.inr r) = .inr (Pulse.source v r) := by
  apply (fromSignal ok stable signals rd seen).resolve_right
  rintro ⟨w,_,_,wr,key,edge,lt,_⟩
  have active : Pulse.live v n (Pulse.clock r) w :=
    past _ seen _ _ edge ⟨Nat.le_refl _,.inr rd⟩
  exact Nat.not_lt_of_ge (last w wr key active.1) lt

#assert_proof_axioms strict
#assert_proof_axioms actualVersion
#assert_proof_axioms fromSignal
#assert_proof_axioms bounded_iff
#assert_proof_axioms lastVisible
#print axioms lastVisible
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
