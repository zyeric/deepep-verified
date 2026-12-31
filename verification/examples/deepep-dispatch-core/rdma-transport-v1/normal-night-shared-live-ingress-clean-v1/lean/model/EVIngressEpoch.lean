import EVIngressLabel

/-! Recover the ingress fiber and full ticket from the retained address and generation. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressEpoch

open CommVerify.DeepEP.Normal.Chain (ByteIx Channel Reader)
open CommVerify.DeepEP.Normal.Chain.Channel (Mem)
open Q1.Progress.Evening (Provider)
open Entrance
open Reference (Component)
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Logical generation of a zero-based ingress ticket. -/
def epoch (a : Channel) (s : D) (i : a.T s) : Nat :=
  i.val / a.capacity

theorem ticketFromSlotEpoch (a : Channel) (s : D) (i : a.T s) :
    i.val = a.slot s i + a.capacity * epoch a s i :=
  (Nat.mod_add_div i.val a.capacity).symm

theorem ticketByteIff (a : Channel) (s : D) (i j : a.T s) (b k : ByteIx) :
    (a.slot s i = a.slot s j ∧ b = k ∧ epoch a s i = epoch a s j) ↔ i = j ∧ b = k := by
  constructor
  · rintro ⟨slot,byte,generation⟩
    refine ⟨Fin.ext ?_,byte⟩
    calc
      i.val = a.slot s i + a.capacity * epoch a s i := ticketFromSlotEpoch a s i
      _ = a.slot s j + a.capacity * epoch a s j := by rw [slot,generation]
      _ = j.val := (ticketFromSlotEpoch a s j).symm
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "b0" => channels u h done fit
local notation "op0" => IngressLabel.event u fit h done
local notation "key0" => IngressLabel.addressKey u fit h done
local notation "number0" => ByteIndex.nativeNumber u fit h done

theorem keyIff (d c s d' c' s' : D) (i j : Nat) :
    key0 d c s i = key0 d' c' s' j ↔
      d = d' ∧ c = c' ∧ s = s' ∧ i = j := by
  constructor
  · intro same
    have outer := eq_of_heq (Sigma.mk.inj same).2
    have inner := Option.some.inj (Option.some.inj outer)
    have fiber : Component.ingress d c s = Component.ingress d' c' s' :=
      congrArg Sigma.fst inner
    obtain ⟨rfl,rfl,rfl⟩ := Component.ingress.inj fiber
    exact ⟨rfl,rfl,rfl,IngressLabel.addressKeyInj u fit h done d c s same⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem addressIff (d c s d' c' s' : D)
    (x : (((Consumer.plan b0 d).chan c)).Mem s) (y : (((Consumer.plan b0 d').chan c')).Mem s') :
    (W2.Rise.model u fit h done).source.g.p.address (op0 d c s x) = (W2.Rise.model u fit h done).source.g.p.address (op0 d' c' s' y) ↔
      d = d' ∧ c = c' ∧ s = s' ∧ Mem.address c x = Mem.address c' y := by
  rw [IngressLabel.address u fit h done d c s x, IngressLabel.address u fit h done d' c' s' y]
  exact keyIff u fit h done d c s d' c' s' _ _

theorem putTakeAddressIff (d c s d' c' s' : D)
    (i : (((Consumer.plan b0 d).chan c)).T s) (j : (((Consumer.plan b0 d').chan c')).T s') (b k : ByteIx)
    (r : Reader) (data : Bool) :
    (W2.Rise.model u fit h done).source.g.p.address (op0 d c s (.put i b)) =
      (W2.Rise.model u fit h done).source.g.p.address (op0 d' c' s' (.take r data j k)) ↔
      d = d' ∧ c = c' ∧ s = s' ∧ (((Consumer.plan b0 d).chan c)).slot s i = (((Consumer.plan b0 d').chan c')).slot s' j ∧ b = k := by
  constructor
  · intro same
    obtain ⟨hd,hc,hs,_⟩ := (addressIff u fit h done d c s d' c' s' (.put i b) (.take r data j k)).mp same
    subst d'
    subst c'
    subst s'
    exact ⟨rfl,rfl,rfl,(IngressLabel.putTakeAlias u fit h done d c s i j b k r data).mp same⟩
  · rintro ⟨rfl,rfl,rfl,slot,byte⟩
    exact (IngressLabel.putTakeAlias u fit h done d c s i j b k r data).mpr ⟨slot,byte⟩

theorem putTakeEpochIff (d c s : D) (i j : (((Consumer.plan b0 d).chan c)).T s) (b k : ByteIx)
    (r : Reader) (data : Bool) :
    ((W2.Rise.model u fit h done).source.g.p.address (op0 d c s (.put i b)) = (W2.Rise.model u fit h done).source.g.p.address (op0 d c s (.take r data j k)) ∧
      epoch (((Consumer.plan b0 d).chan c)) s i = epoch (((Consumer.plan b0 d).chan c)) s j) ↔ i = j ∧ b = k := by
  have alias := IngressLabel.putTakeAlias u fit h done d c s i j b k r data
  constructor
  · rintro ⟨same,generation⟩
    obtain ⟨slot,byte⟩ := alias.mp same
    exact (ticketByteIff (((Consumer.plan b0 d).chan c)) s i j b k).mp ⟨slot,byte,generation⟩
  · intro full
    obtain ⟨slot,byte,generation⟩ := (ticketByteIff (((Consumer.plan b0 d).chan c)) s i j b k).mpr full
    exact ⟨alias.mpr ⟨slot,byte⟩,generation⟩

theorem numberPut (d c s : D) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    number0 (op0 d c s (.put i b)) =
      (((Consumer.plan b0 d).chan c)).slot s i + (((Consumer.plan b0 d).chan c)).capacity * epoch (((Consumer.plan b0 d).chan c)) s i + 1 :=
  (IngressLabel.putLabel u fit h done d c s i b).2.2.1.trans
    (congrArg (fun ticket => ticket + 1) (ticketFromSlotEpoch (((Consumer.plan b0 d).chan c)) s i))

theorem numberTake (d c s : D) (r : Reader) (data : Bool) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    number0 (op0 d c s (.take r data i b)) =
      (((Consumer.plan b0 d).chan c)).slot s i + (((Consumer.plan b0 d).chan c)).capacity * epoch (((Consumer.plan b0 d).chan c)) s i + 1 :=
  (IngressLabel.takeLabel u fit h done d c s r data i b).2.1.trans
    (congrArg (fun ticket => ticket + 1) (ticketFromSlotEpoch (((Consumer.plan b0 d).chan c)) s i))

#assert_proof_axioms ticketFromSlotEpoch
#assert_proof_axioms ticketByteIff
#assert_proof_axioms keyIff
#assert_proof_axioms addressIff
#assert_proof_axioms putTakeAddressIff
#assert_proof_axioms putTakeEpochIff
#assert_proof_axioms numberPut
#assert_proof_axioms numberTake

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressEpoch
