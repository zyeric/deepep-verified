import NWOpenCall

/-! Finite input result. The completion and all posting references
are fixed uniformly over retained source executions. Matching a
preselected posting is possible exactly under the original Due test.
There is no bound n ≤ m. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open EveningC (Read)
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k b : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {p : Posting v} {q : Posting t}
    {X : Execution Pulse.Node Nat} {A : Execution (Event p) Nat}
    {c : D} {w : Word} {l : L}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "source0" => _root_.W2.Stream.trace u.bytes cold p

local notation "mix" argH:arg => WireBridge.code model0 q argH
local notation "view0" => WireBridge.slice model0 q
local notation "strong0" argH:arg => allRequests u fit h done q argH X
local notation "arm0" argH:arg => Receipt.code (mix argH) (strong0 argH)
local notation "front0" argH:arg => Receipt.cut view0 (strong0 argH)

def Served (cold : v.state 0 = Pair.initial B) (n : Nat) :=
  ∃ t m, ∃ same : Viability.PairedSame v t n, ∃ call : Established u fit t m,
    let h := call.history.1.progress.readings m
    let first := call.history.1.progress.first
    let z := W2.Rise.model u fit h first.1
    (∀ q : Posting t, ∃ H Y, Definite.Observations u fit h first.1 q H Y ∧
        OriginalReads z q H Y ∧ Threaded u fit h first.1 same cold q H Y ∧
        ∀ J Z, BasisGraph z q J Z → H = J ∧ Y = Z) ∧
    ∀ p : Posting v, Cross.Due p n ↔ ∃ q : Posting t, ∃ H Y,
      Threaded u fit h first.1 same cold q H Y ∧ Shared u fit h first.1 cold n p q H Y

theorem everyPrefix (cold : v.state 0 = Pair.initial B) (n : Nat) :
    ReadInputs v n ↔ Served u fit cold n := by
  rw [continuation_iff u fit cold n]
  constructor
  · rintro ⟨t,m,same,call,all,due⟩
    refine ⟨t,m,same,call,?_⟩
    intro h first z
    refine ⟨?_,?_⟩
    · intro q
      obtain ⟨H,Y,obs,raw,binding,only⟩ := all q
      exact ⟨H,Y,obs,raw,thread u fit h first.1 obs raw binding,only⟩
    intro p
    rw [due p]
    constructor
    · rintro ⟨q,keep⟩
      obtain ⟨H,Y,obs,raw,binding,_⟩ := all q
      have entry := thread u fit h first.1 obs raw binding
      exact ⟨q,H,Y,entry,(entry.posting p).mp keep⟩
    rintro ⟨q,H,Y,entry,together0⟩
    exact ⟨q,(entry.posting p).mpr together0⟩
  rintro ⟨t,m,same,call,all,due⟩
  refine ⟨t,m,same,call,?_⟩
  intro h first z
  refine ⟨?_,?_⟩
  · intro q
    obtain ⟨H,Y,obs,raw,entry,only⟩ := all q
    exact ⟨H,Y,obs,raw,entry.toBinding,only⟩
  intro p
  rw [due p]
  constructor
  · rintro ⟨q,H,Y,entry,together0⟩
    exact ⟨q,(entry.posting p).mpr together0⟩
  rintro ⟨q,keep⟩
  obtain ⟨H,Y,_,_,entry,_⟩ := all q
  exact ⟨q,H,Y,entry,(entry.posting p).mp keep⟩

#assert_proof_axioms everyPrefix
#print axioms everyPrefix
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
