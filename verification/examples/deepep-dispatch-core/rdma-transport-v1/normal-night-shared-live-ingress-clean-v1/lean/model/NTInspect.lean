import NTNative

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess

open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join

set_option maxRecDepth 65536
set_option maxHeartbeats 240000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "z0" => W2.Rise.model u fit h done
local notation "b0" => channels u h done fit
local notation "op0" => IngressLabel.event u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "parts0" => Original.parts b0 (Entrance.run b0)

variable {p : Posting v}

/-- The added word-level check includes skipped readers. Its source can
    already be a live write while inspection is still outside the cut. -/
theorem checkAt {H : Checks p → (z0).source.g.E} {Y : Execution (Carrier z0 p) Nat}
    (g : Join.Recorded z0 p H Y) (x : Checks p) :
    ∃ d c s : D, ∃ r : Reader, ∃ j land i : Nat, ∃ ticket : ((Consumer.plan b0 d).chan c).T s,
      ticket.val = j ∧ (get ((Consumer.plan b0 d).chan c).p s ticket.val).mask = Y.readValue (.inr x) ∧
      land < i ∧
      (∀ k, (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl (H x)) = .write ↔ land < k) ∧
      (∀ k, (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inr x) = .read ↔ i < k) ∧
      (∀ k w a, EveningC.Read (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)) (maskX Y (Live z0 p k)) (.inr x) w a ↔
        w = .inl (H x) ∧ a = Y.readValue (.inr x) ∧ i < k) ∧
      ((Y.readValue (.inr x)).testBit r.val = false →
        NoCopy v d c s r j i ∧
        ∀ k b, (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl (op0 d c s (.take r true ticket b))) = .other) ∧
      ((Y.readValue (.inr x)).testBit r.val = true →
        ∃ a : Visit v d n, probe a p = x ∧ a.clock.inspect = i ∧ i < a.clock.copy) := by
  obtain ⟨d,c,s,r,j,t,send,land,i,close,report,pack,row,window,_⟩ := g.checks x
  have stream : ((Consumer.plan b0 d).chan c).p s = Bridge.packets B d c s :=
    congrFun ((Provided.layout (b0 d)).streams c) s
  have bound : j < ((Consumer.plan b0 d).chan c).n s := by
    change j < (((Consumer.plan b0 d).chan c).p s).length
    rw [stream,Bridge.packets,List.length_map,← row.token.ticket]
    exact (B.slice c).ticket_lt row.token.hit
  let ticket : ((Consumer.plan b0 d).chan c).T s := ⟨j,bound⟩
  have mask : (get ((Consumer.plan b0 d).chan c).p s ticket.val).mask = Y.readValue (.inr x) := by
    rw [row.mask]
    change (((((Consumer.plan b0 d).chan c).p s)[j]?).getD default).mask = _
    rw [stream,Bridge.packets]
    rw [List.getElem?_map,← row.token.ticket,
      List.getElem?_eq_getElem ((B.slice c).ticket_lt row.token.hit),
      (B.slice c).lookup row.token.hit] <;> rfl
  refine ⟨d,c,s,r,j,land,i,ticket,rfl,mask,window.ordered.2.1,?_,?_,?_,?_,?_⟩
  · intro k
    exact (_root_.W2.Mask.wr (P:=(added z0 p (Join.guarded u h.cold p n) H)) (s:=Live z0 p k) (i:=.inl (H x))).trans
      ⟨fun hit => (window.physical k).mp hit.1,
        fun atLand => ⟨(window.physical k).mpr atLand,row.joined.write⟩⟩
  · intro k
    exact (_root_.W2.Mask.rd (P:=(added z0 p (Join.guarded u h.cold p n) H)) (s:=Live z0 p k) (r:=.inr x)).trans
      ⟨fun hit => (window.inspected k).mp hit.1,
        fun atRead => ⟨(window.inspected k).mpr atRead,row.joined.read⟩⟩
  · intro k w a
    constructor
    · intro rd
      have source : w = .inl (H x) := rd.source.symm.trans row.joined.source
      have value : a = Y.readValue (.inr x) := rd.loaded.symm
      exact ⟨source,value,(window.inspected k).mp (_root_.W2.Mask.rd.mp rd.read).1⟩
    · rintro ⟨rfl,rfl,tick⟩
      exact (row.cuts k).mpr tick
  · intro off
    have offByte : (get ((Consumer.plan b0 d).chan c).p s ticket.val).mask.testBit r.val = false := by
      rw [mask]
      exact off
    refine ⟨?_,fun k => nativeMiss u fit h done (p:=p) (H:=H) k d c s r ticket offByte⟩
    rcases row.branch with ⟨_,_,skip,_⟩ | ⟨on,_⟩
    · exact skip
    · exact False.elim (Bool.false_ne_true (off.symm.trans on))
  · intro on
    rcases row.branch with ⟨off,_⟩ | ⟨_,a,names,probeEq,_,_⟩
    · exact False.elim (Bool.false_ne_true (off.symm.trans on))
    refine ⟨a,probeEq,names.inspected,?_⟩
    rw [← names.inspected]
    exact a.line.path.order.1

#assert_proof_axioms checkAt

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess
