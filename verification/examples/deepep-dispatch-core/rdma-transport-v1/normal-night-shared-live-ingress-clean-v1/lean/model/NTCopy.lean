import NTReuseTrace
import NTAccessPut

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 240000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "md0" => W2.Rise.model u fit h done
local notation "ch0" => channels u h done fit
local notation "ev0" => IngressLabel.event u fit h done
local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "num0" => mixedSerial u fit h done p
local notation "q0" => mixedQuiet u fit h done p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "L0" => Live md0 p

/-- Every native ticket comes from a nonempty dispatch mask. The
    ticket is an absolute index into this source's filtered stream. -/
theorem ticketBit (d c s : D) (i : ((Consumer.plan ch0 d).chan c).T s) :
    i.val < (B.slice c).total d s ∧
    (∀ r : Reader, (get ((Consumer.plan ch0 d).chan c).p s i.val).mask.testBit r.val =
      ((B.slice c).cfg d r).routed s i.val) ∧
    ∃ r : Reader, (get ((Consumer.plan ch0 d).chan c).p s i.val).mask.testBit r.val = true := by
  have stream : ((Consumer.plan ch0 d).chan c).p s = Bridge.packets B d c s :=
    congrFun ((Provided.layout (ch0 d)).streams c) s
  have bound : i.val < (B.slice c).total d s := by
    have lt := i.isLt
    change i.val < (((Consumer.plan ch0 d).chan c).p s).length at lt
    rw [stream,Bridge.packets,List.length_map] at lt
    exact lt
  obtain ⟨t,mem,eq⟩ := (B.slice c).atTicket bound
  have mask : (get ((Consumer.plan ch0 d).chan c).p s i.val).mask = (B.slice c).flags s d t := by
    change (((((Consumer.plan ch0 d).chan c).p s)[i.val]?).getD default).mask = _
    rw [stream,Bridge.packets]
    rw [List.getElem?_map,← eq,List.getElem?_eq_getElem ((B.slice c).ticket_lt mem),
      (B.slice c).lookup mem] <;> rfl
  refine ⟨bound,?_,?_⟩
  · intro r
    rw [mask,← eq,(B.slice c).routed r mem]
  · have witness : ∀ bits : Fin 256, bits.val ≠ 0 → ∃ r : Reader, bits.val.testBit r.val = true := by
      decide +kernel
    rw [mask]
    exact witness ((B.slice c).mask s d ((B.slice c).first s + t)) (((B.slice c).mem d s t).mp mem).2

theorem copyOfBit (q : Posting v) (d c s : D) (r : Reader) (i : ((Consumer.plan ch0 d).chan c).T s)
    (hit : (get ((Consumer.plan ch0 d).chan c).p s i.val).mask.testBit r.val = true) :
    ∃ x : Visit v d n, EveningC.Identifies x.row c s r i.val ∧
      ∀ b k, Live md0 q k (.inl (ev0 d c s (.take r true i b))) ↔ x.clock.copy < k := by
  have tk := ticketBit u fit h done d c s i
  obtain ⟨x,id0⟩ := visitOfTaken (d:=d) (c:=c) (s:=s) (r:=r) (j:=i.val)
    h.cold ((EveningC.takenAtDone h.cold done.complete).mpr ⟨tk.1,(tk.2.1 r).symm.trans hit⟩)
  obtain ⟨j,eq,_,times⟩ := locatedTake u fit h done q x c s r i.val id0
  have same : j = i := Fin.ext eq
  subst j
  exact ⟨x,id0,times⟩

/-- For any selected earlier reader, any active same-slot later
    native put already has that old payload take in its original cut.
    The proof uses the old wait and the new pack, not just ticket order. -/
theorem payloadBeforePut {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (g : Join.Recorded md0 p H Y)
    (d c s : D) (r : Reader) (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (need : ((Consumer.plan ch0 d).chan c).needed r s i b true)
    (older : i.val < j.val)
    (slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j) :
    ∀ k, L0 k (.inl (ev0 d c s (.put j b))) →
      L0 k (.inl (ev0 d c s (.take r true i b))) := by
  intro k entered
  have wr := (IngressAccess.putWrite u fit h done (p:=p) (H:=H) k d c s j b).mpr entered
  rcases (IngressAccess.putWhenPayload u fit h done g k d c s j b).mp wr with stop|⟨r',read⟩
  · obtain ⟨_,_,_,_,same,_,_⟩ := W2.Rise.usable u fit h done
    change W2.Full.prefixAt md0 k (ev0 d c s (.take r true i b))
    rw [same]
    exact .inl stop
  obtain ⟨live,on⟩ := (present u fit h done p H k d c s r' true j b).mp read
  obtain ⟨x,keyX,atX⟩ := copyOfBit u fit h done p d c s r i need
  obtain ⟨y,keyY,atY⟩ := copyOfBit u fit h done p d c s r' j on
  have cap : ((Consumer.plan ch0 d).chan c).capacity = 4 := (rings u h done fit d c).1
  change i.val % ((Consumer.plan ch0 d).chan c).capacity = j.val % ((Consumer.plan ch0 d).chan c).capacity at slot
  rw [cap] at slot
  have forward := (Line.rdmaReuse x.line y.line (keyX.channel.trans keyY.channel.symm)
    (keyX.sender.trans keyY.sender.symm) (by rw [keyX.absolute,keyY.absolute]; exact older)
    (by rw [keyX.absolute,keyY.absolute]; exact slot)).1
  obtain ⟨ab,bc,cd,de,ef,fg,_⟩ := y.line.ordered
  have packCopy : y.clock.pack < y.clock.copy :=
    Nat.lt_trans ab (Nat.lt_trans bc (Nat.lt_trans cd (Nat.lt_trans de (Nat.lt_trans ef fg))))
  exact (atX b k).mpr (Nat.lt_trans x.line.path.order.2.1
    (Nat.lt_trans forward (Nat.lt_trans packCopy ((atY b k).mp live))))

theorem writeBeforeWrite {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (g : Join.Recorded md0 p H Y) (d c s : D)
    (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (older : i.val < j.val) (slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j) :
    ∀ k, L0 k (.inl (ev0 d c s (.put j b))) → L0 k (.inl (ev0 d c s (.put i b))) := by
  obtain ⟨r,on⟩ := (ticketBit u fit h done d c s i).2.2
  exact fun k live => reusePutLive u fit h done (p:=p) k d c s r true i b on
    (payloadBeforePut u fit h done g d c s r i j b on older slot k live)

#assert_proof_axioms ticketBit
#assert_proof_axioms copyOfBit
#assert_proof_axioms payloadBeforePut
#assert_proof_axioms writeBeforeWrite
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
