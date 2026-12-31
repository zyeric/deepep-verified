import NTOpenTime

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

/-- These facts are about the input trace. There is no completion,
    receiver, posting, selected reference or candidate execution here. -/
def Decisions (v : Pair.Trace B) (k : Nat) :=
  ∀ d c s r j i, i < k →
    (((v.channel c).event d r i = some (.skip s j)) →
       ((B.slice c).cfg d r).routed s j = false ∧
       Occurred v i d c s r j .metadata ∧
       (∀ a, ¬ Access (v.channel c) d s r j .copy a) ∧
       (∀ a, ¬ Access (v.channel c) d s r j .wait a)) ∧
    (Access (v.channel c) d s r j .wait i →
       ((B.slice c).cfg d r).routed s j = true ∧
       ∃ a b, a < b ∧ b < i ∧ Access (v.channel c) d s r j .metadata a ∧
         Access (v.channel c) d s r j .copy b)

theorem decisionAt (cold : v.state 0 = Pair.initial B)
    (arrived : Native.Joint.Occurrence (v.channel c) d r s j .close i) :
    ∃ a, Native.Inspects (v.channel c) d r s a j ∧
      Native.Route (v.channel c) d r s a i j := by
  have record := Native.cursor (v.channel c) (Native.coldChannel v cold c) d r s (i+1)
  obtain ⟨a,b,_,check,choice⟩ := record.finished j arrived.cross.2
  have eq := arrived.unique (Native.Joint.atClose choice)
  subst b
  exact ⟨a,check,choice⟩

theorem decisions (cold : v.state 0 = Pair.initial B) (k : Nat) :
    Decisions v k := by
  intro d c s r j i _
  constructor
  · intro skipped
    have end0 : Native.Joint.Occurrence (v.channel c) d r s j .close i := ⟨_,skipped,.skip⟩
    obtain ⟨a,seen,route⟩ := decisionAt cold end0
    rcases route with ⟨off,lt,_⟩|⟨_,_,_,_,_,waiting⟩
    · refine ⟨off,⟨a,.inspect seen.2.2,lt⟩,?_,?_⟩
      · intro b act
        cases act with
        | copy ev => exact Bool.false_ne_true (off.symm.trans (copyStep ev).1)
      intro b act
      have eq := end0.unique act.position
      subst b
      cases act with
      | wait ev => cases Option.some.inj (skipped.symm.trans ev)
    cases Option.some.inj (skipped.symm.trans waiting.2.2)
  intro waiting
  obtain ⟨a,seen,route⟩ := decisionAt cold waiting.position
  rcases route with ⟨_,_,skipped⟩|⟨on,b,ab,bi,cpy,_⟩
  · cases waiting with
    | wait ev => cases Option.some.inj (skipped.2.2.symm.trans ev)
  obtain ⟨_,actual⟩ := cpy.2.2
  exact ⟨on,a,b,ab,bi,.inspect seen.2.2,.copy actual⟩

theorem presentCopy (seen : Access (v.channel c) d s r j .copy i) :
    j < (B.slice c).total d s ∧ ((B.slice c).cfg d r).routed s j = true := by
  cases seen with
  | copy ev =>
    have eq := (copyStep ev).2.2.2.2.2.1
    rw [eq] at ev
    have hit : Copy (v.channel c) d r s j (issued (v.channel c) d r i) i := ⟨ev,rfl⟩
    exact ⟨hit.range,hit.hit⟩

#assert_proof_axioms decisionAt
#assert_proof_axioms decisions
#assert_proof_axioms presentCopy
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
