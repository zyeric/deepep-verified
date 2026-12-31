import NTLocal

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

/-- Optional test for the *additional*, completion-only byte plane.
    It refers to the selected writer's version, not its value or an
    expected writer. Each at-risk reader tests just the next alias.
    There are no tests on unexposed inactive slots, data copies,
    independent word-mask checks, or controls. -/
def NextLimit (q : Posting t) (H : Checks q → (mdl).source.g.E)
    (k : Nat) (C : Execution (Carrier mdl q ⊕ Pulse.Node) Nat) :=
  let P := maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)
  ∀ d c s, ∀ r : Reader, ∀ i next : ((Consumer.plan orig d).chan c).T s, ∀ b : ByteIx,
    let a : Carrier mdl q ⊕ Pulse.Node := .inl (.inl (op d c s (.take r false i b)))
    P.access a = .read → next.val = i.val + 4 →
    (∃ l, ¬t.Finished l ∧ Live mdl q l (.inl (op d c s (.put next b)))) →
    mixedSerial u fit h done q (C.readsFrom a) < next.val + 1

def AllReads (q : Posting t) (H : Checks q → (mdl).source.g.E)
    (Y : Execution (Carrier mdl q) Nat) (k : Nat) (C : Execution (Carrier mdl q ⊕ Pulse.Node) Nat) :=
  let P := maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)
  let original := WireBridge.run mdl q H Y
  ∀ a, P.access a = .read →
    C.readsFrom a=original.readsFrom a ∧ C.readValue a=original.readValue a

theorem nextAlias {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (g : Join.Recorded mdl q H Y) (d c s : D)
    (i j : ((Consumer.plan orig d).chan c).T s) (b : ByteIx)
    (older : i.val < j.val)
    (slot : ((Consumer.plan orig d).chan c).slot s i = ((Consumer.plan orig d).chan c).slot s j)
    (early : ∃ l, ¬t.Finished l ∧ Live mdl q l (.inl (op d c s (.put j b)))) :
    ∃ next : ((Consumer.plan orig d).chan c).T s, next.val = i.val + 4 ∧ next.val ≤ j.val ∧
      ∃ l, ¬t.Finished l ∧ Live mdl q l (.inl (op d c s (.put next b))) := by
  have cap : ((Consumer.plan orig d).chan c).capacity = 4 := (rings u h done fit d c).1
  change i.val % ((Consumer.plan orig d).chan c).capacity = j.val % ((Consumer.plan orig d).chan c).capacity at slot
  rw [cap] at slot
  have le : i.val+4 ≤ j.val := by omega
  let next : ((Consumer.plan orig d).chan c).T s := ⟨_,Nat.lt_of_le_of_lt le j.isLt⟩
  have step : next.val = i.val + 4 := rfl
  refine ⟨next,step,le,?_⟩
  by_cases eq : next = j
  · rw [eq]
    exact early
  have lt : next.val < j.val := Nat.lt_of_le_of_ne le (fun same => eq (Fin.ext same))
  have alias : ((Consumer.plan orig d).chan c).slot s next = ((Consumer.plan orig d).chan c).slot s j := by
    change next.val % ((Consumer.plan orig d).chan c).capacity = j.val % ((Consumer.plan orig d).chan c).capacity
    rw [cap,step]
    omega
  obtain ⟨l,cut,hit⟩ := early
  exact ⟨l,cut,writeBeforeWrite u fit h done g d c s next j b lt alias l hit⟩

theorem limitIff {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (fixed0 : OnGraph mdl) (g : Join.Recorded mdl q H Y)
    {C : Execution sumE Nat} (cap : AtWindow u fit h done q H k C) :
    NextLimit u fit h done q H k C ↔ AllReads u fit h done q H Y k C := by
  constructor
  · intro limit a read
    rcases onlyLateMask u fit h done fixed0 g cap read with yes|⟨_,d,c,s,r,i,j,b,rfl,rf,_,_,lt,slot,early⟩
    · exact yes
    obtain ⟨next,step,le,first⟩ := nextAlias u fit h done g d c s i j b lt slot early
    have test := limit d c s r i next b read step first
    rw [rf] at test
    have num : mixedSerial u fit h done q (.inl (.inl (op d c s (.put j b)))) = j.val + 1 :=
      (IngressLabel.putLabel u fit h done d c s j b).2.2.1
    rw [num] at test
    exact (Nat.not_lt_of_ge (Nat.add_le_add_right le 1) test).elim
  intro same d c s r i next b a read step _
  have ident : (WireBridge.run mdl q H Y).readsFrom a = .inl (.inl (op d c s (.put i b))) :=
    congrArg Sum.inl ((g.actual.physicalData (op d c s (.take r false i b))).1.trans
      (congrArg Sum.inl (IngressLabel.takeLabel u fit h done d c s r false i b).2.2.2))
  have num : mixedSerial u fit h done q (.inl (.inl (op d c s (.put i b)))) = i.val + 1 :=
      (IngressLabel.putLabel u fit h done d c s i b).2.2.1
  rw [(same a read).1,ident,num,step]
  omega

#assert_proof_axioms nextAlias
#assert_proof_axioms limitIff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
