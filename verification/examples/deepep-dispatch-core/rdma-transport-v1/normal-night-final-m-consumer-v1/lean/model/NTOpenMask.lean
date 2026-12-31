import NTOpenTime
import NTInspection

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

/-- Every check that actually ran before k is found with the exact
    input event and value. In particular the test of a zero bit is a
    read, even if no later action of its reader has occurred yet. -/
theorem maskAt {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y)
    (same : Viability.PairedSame v t n) (le : k ≤ n)
    {C : Execution sumE Nat} (valid : Consistent (maskP (prog H) (dates k)) C)
    {x : Checks q} (key : CheckKey x d c s r j)
    (actual : Access (v.channel c) d s r j .metadata i) (before : i < k) :
    let a : sumE := .inl (.inr x)
    (v.channel c).event d r i = some (.inspect s j (j%4) (C.readValue a)) ∧
    EveningC.Read (maskP (prog H) (dates k)) C a (.inl (.inl (H x))) (Y.readValue (.inr x)) ∧
    (C.readValue a).testBit r.val = ((B.slice c).cfg d r).routed s j ∧
    ((C.readValue a).testBit r.val = false →
      ¬ Occurred v n d c s r j .copy ∧ ¬ Occurred v n d c s r j .wait) := by
  intro a
  have g := whole.call.result.recorded
  obtain ⟨dd,cc,ss,rr,jj,token,send,land,ii,close,report,pack,row,_⟩ := g.checks x
  have name : CheckKey x dd cc ss rr jj := ⟨ii,.inspect row.logged,row.named⟩
  obtain ⟨hd,hc,hs,hr,hj⟩ := name.names key
  subst dd
  subst cc
  subst ss
  subst rr
  subst jj
  have entered := Nat.lt_of_lt_of_le before le
  have seen := _root_.W2.Stream.copyAccess same actual entered
  have eq : ii = i := (show Access (t.channel c) d s r j .metadata ii from .inspect row.logged).unique seen
  subst ii
  have rd : (maskP (prog H) (dates k)).access a=.read :=
    _root_.W2.Mask.rd.mpr ⟨(inspectTime u fit h done seen key).mpr before,row.joined.read⟩
  have check := whole.matched k C valid x.val (.inr x) rfl rd
  rw [row.joined.source] at check
  have value : C.readValue a = Y.readValue (.inr x) := check.loaded
  refine ⟨?_,check,?_,?_⟩
  · rw [value]
    exact ((W2Cut.common same c).events entered d r).trans row.logged
  · rw [value]
    exact row.tested
  intro off
  rw [value] at off
  rcases row.branch with ⟨_,_,miss,_⟩|⟨on,_⟩
  · rw [seenIff same (Nat.le_refl n),seenIff same (Nat.le_refl n)]
    constructor
    · rintro ⟨j0,hit,_⟩
      cases (miss .copy j0 hit).1
    rintro ⟨j0,hit,_⟩
    cases (miss .wait j0 hit).1
  exact False.elim (Bool.false_ne_true (off.symm.trans on))

theorem everyMask {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y)
    (same : Viability.PairedSame v t n) (le : k ≤ n)
    (actual : Access (v.channel c) d s r j .metadata i) (before : i < k) :
    ∃ x : Checks q, CheckKey x d c s r j ∧
      (∀ y, CheckKey y d c s r j → y=x) ∧
      ∀ C, Consistent (maskP (prog H) (dates k)) C →
        let a : sumE := .inl (.inr x)
        (v.channel c).event d r i = some (.inspect s j (j%4) (C.readValue a)) ∧
        EveningC.Read (maskP (prog H) (dates k)) C a (.inl (.inl (H x))) (Y.readValue (.inr x)) ∧
        (C.readValue a).testBit r.val = ((B.slice c).cfg d r).routed s j ∧
        ((C.readValue a).testBit r.val = false →
          ¬ Occurred v n d c s r j .copy ∧ ¬ Occurred v n d c s r j .wait) := by
  obtain ⟨x,key,_⟩ := (inspectIff u fit h done same le whole.call.result.recorded
    (d:=d) (c:=c) (s:=s) (r:=r) (j:=j)).mp ⟨i,actual,before⟩
  exact ⟨x,key,fun _ other => other.only key,fun _ valid =>
    maskAt u fit h done whole same le valid key actual before⟩

#assert_proof_axioms maskAt
#assert_proof_axioms everyMask
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
