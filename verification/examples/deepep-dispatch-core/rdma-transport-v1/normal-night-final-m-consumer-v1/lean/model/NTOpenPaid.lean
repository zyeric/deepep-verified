import NTOpenHold
import NTInlet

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

/-- A legal native ticket has at least one routed reader. Consequently
    the completion disjunct is redundant for the ingress payload writer,
    including any padding position. -/
theorem storeIff {H : Checks q → (mdl).source.g.E}
    (inv : Inventory u fit h done v k q H)
    (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B) (le : k ≤ n)
    (d c s : D) (i : ((Consumer.plan orig d).chan c).T s) (b : ByteIx) :
    (maskP (prog H) (dates k)).access (.inl (.inl (op d c s (.put i b))))=.write ↔
      ∃ r : Reader, Occurred v k d c s r i.val .copy := by
  rw [inv.stores d c s i b]
  refine ⟨?_,Or.inr⟩
  rintro (finished|hit)
  · obtain ⟨r,bit⟩ := (ticketBit u fit h done d c s i).2.2
    have stop := (finishes cold h.cold same le).mpr finished
    obtain ⟨_,_,_,_,eq,_,_⟩ := W2.Rise.usable u fit h done
    refine ⟨r,(inv.copies d c s r i b).mp
      ((present u fit h done q H k d c s r true i b).mpr ⟨?_,bit⟩)⟩
    change W2.Full.prefixAt mdl k (op d c s (.take r true i b))
    rw [eq]
    exact .inl stop
  exact hit

/-- One physical overwrite suffices to exhibit a lane that already
    copied the new ticket. All earlier aliases have drained by that
    time. The cut execution itself orders their selected byte reads
    before the overwrite. No claim is made about an inactive read. -/
def Paid (v : Pair.Trace B) (k : Nat) (q : Posting t)
    (H : Checks q → (mdl).source.g.E) (T : Execution (Carrier mdl q ⊕ Pulse.Node) Nat) :=
  ∀ d c s, ∀ i : ((Consumer.plan orig d).chan c).T s, ∀ b : ByteIx,
    (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)).access (.inl (.inl (op d c s (.put i b))))=.write ↔
      ∃ r : Reader, Occurred v k d c s r i.val .copy ∧
        ∀ j : ((Consumer.plan orig d).chan c).T s, j.val < i.val → j.val % 4 = i.val % 4 →
          Cleared v k d c s r j.val i.val ∧
          ∀ a : Reader, ((B.slice c).cfg d a).routed s j.val = true →
            Occurred v k d c s a j.val .copy ∧ Occurred v k d c s a j.val .wait ∧
            T.cause (.inl (.inl (op d c s (.take a true j b)))) (.inl (.inl (op d c s (.put i b))))

theorem paid {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y)
    (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B) (le : k ≤ n)
    {T : Execution sumE Nat} (ok : DataCut u fit h done q H k T) :
    Paid u fit h done v k q H T := by
  have g := whole.call.result.recorded
  have inv := inventory u fit h done g same cold le
  intro d c s i b
  have iff0 := storeIff u fit h done inv same cold le d c s i b
  constructor
  · intro write
    obtain ⟨r,hit⟩ := iff0.mp write
    refine ⟨r,hit,?_⟩
    intro j lt mod0
    have earlier := cleared u fit h done whole same le i hit lt mod0
    refine ⟨earlier,?_⟩
    intro a active
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,lanes⟩ := earlier
    obtain ⟨_,_,_,_,_,past⟩ := lanes a
    have slot : ((Consumer.plan orig d).chan c).slot s j = ((Consumer.plan orig d).chan c).slot s i := by
      change j.val % ((Consumer.plan orig d).chan c).capacity = i.val % ((Consumer.plan orig d).chan c).capacity
      have size : ((Consumer.plan orig d).chan c).capacity = 4 := (rings u h done fit d c).1
      rw [size]
      exact mod0
    exact ⟨(past .copy).1.mpr active,(past .wait).1.mpr active,
      payloadProtect u fit h done g ok.1 ok.2.1 d c s a j i b
        (((ticketBit u fit h done d c s j).2.1 a).trans active) lt slot
        ((IngressAccess.putWrite u fit h done (p:=q) (H:=H) k d c s i b).mp write)⟩
  rintro ⟨r,actual,_⟩
  exact iff0.mpr ⟨r,actual⟩

#assert_proof_axioms storeIff
#assert_proof_axioms paid
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
