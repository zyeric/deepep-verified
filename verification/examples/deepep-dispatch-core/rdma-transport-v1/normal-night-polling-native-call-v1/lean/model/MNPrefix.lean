import MNCall
import EVTransfer
import EVPulseAcross

/-! Bind the receiver posting and the physical reference to the same
completed continuation. A transfer of a logical execution can still
depend on that execution. The reference H,Y cannot depend on it.
Original control reads are recovered on the open source clock, even
if the prefix is longer than the first completion. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 9200000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider t m} {done : t.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {q : Posting t} {H : Checks q → z.source.g.E}
    {Y : Execution (Carrier z q) Nat} {c : D} {w : Word} {l : L}

theorem includesAt (same : Viability.PairedSame v t n) (kept : Cross.Includes same p q)
    (le : k ≤ n) : Cross.Includes (Cross.shorter same le) p q := by
  intro issue sent early
  exact kept issue sent (Nat.lt_of_lt_of_le early le)

theorem keepsAt (same : Viability.PairedSame v t n) (kept : Cross.Keeps same p q)
    (le : k ≤ n) : Cross.Keeps (Cross.shorter same le) p q :=
  ⟨includesAt same kept.1 le,includesAt (_root_.W2.Stream.reverse same) kept.2 le⟩

theorem birthSame (cold : v.state 0 = Pair.initial B) (same : Viability.PairedSame v t n)
    (rd : Pulse.Reads v n (.get c w i l)) :
    NativeBirth v i c w l j ↔ NativeBirth t i c w l j := by
  rw [nativeBirth_iff cold,nativeBirth_iff (same.1.symm.trans cold),← Pulse.source_iff (v := v) (c := c),
    ← Pulse.source_iff (v := t) (c := c),(Pulse.sourceSame same rd).1]

/-- Membership at k also excludes any spurious read of an unselected
lane or site. The witness names a real writer in v, not just in t. -/
def Original (v : Pair.Trace B) (n : Nat) (z : Supplied u fit h done) (q : Posting t)
    (H : Checks q → z.source.g.E) (Y : Execution (Carrier z q) Nat) :=
  ∀ k, k ≤ n → ∀ i c w l j,
    Hit z q H Y k i c w l j ↔
      i < k ∧ AtRead (v.channel c) i w l ∧ NativeBirth v i c w l j

theorem original (cold : v.state 0 = Pair.initial B) (same : Viability.PairedSame v t n)
    (raw : OriginalReads z q H Y) : Original v n z q H Y := by
  intro k le i c w l j
  rw [hit_iff]
  constructor
  · rintro ⟨early,_,ask,b⟩
    have read := (Pulse.readSame same (.get c w i l)).mpr ⟨Nat.lt_of_lt_of_le early le,ask⟩
    exact ⟨early,read.2,(birthSame cold same read).mpr b⟩
  rintro ⟨early,ask,b⟩
  have read : Pulse.Reads v n (.get c w i l) := ⟨Nat.lt_of_lt_of_le early le,ask⟩
  have copied := (Pulse.readSame same _).mp read
  obtain ⟨_,_,_,before,_⟩ := raw c i w l copied.2
  exact ⟨early,before,copied.2,(birthSame cold same read).mp b⟩

def AllCuts (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (z : Supplied u fit h done) (p : Posting v) (q : Posting t)
    (H : Checks q → z.source.g.E) (Y : Execution (Carrier z q) Nat) :=
  ∀ k, ∀ le : k ≤ n,
    Cross.Transfers z (Cross.shorter same le) cold p q ∧ Coupled z q H Y k cold p q

theorem keeps_iff (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (base : OnGraph z) (obs : Recorded z q H Y) :
    Cross.Keeps same p q ↔ AllCuts same cold z p q H Y := by
  constructor
  · intro kept k le
    have atK := keepsAt same kept le
    exact ⟨Cross.transfers base.base.endpoint atK cold,
      (coupled_iff base obs (Cross.shorter same le) cold p q).mpr atK⟩
  intro all
  exact (coupled_iff base obs same cold p q).mp (all n (Nat.le_refl n)).2

structure Binding (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (z : Supplied u fit h done) (q : Posting t)
    (H : Checks q → z.source.g.E) (Y : Execution (Carrier z q) Nat) : Prop where
  original : Original v n z q H Y
  compatible : ∀ p : Posting v, Cross.Keeps same p q ↔ AllCuts same cold z p q H Y

def Continuation (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (n : Nat) :=
  ∃ t m, ∃ same : Viability.PairedSame v t n, ∃ call : Established u fit t m,
    let h := call.history.1.progress.readings m
    let first := call.history.1.progress.first
    let z := W2.Rise.model u fit h first.1
    (∀ q : Posting t, ∃ H Y, Definite.Observations u fit h first.1 q H Y ∧
        OriginalReads z q H Y ∧ Binding same cold z q H Y ∧
        ∀ J Z, BasisGraph z q J Z → H = J ∧ Y = Z) ∧
    ∀ p : Posting v, Cross.Due p n ↔ ∃ q : Posting t, Cross.Keeps same p q

theorem continuation_iff (u : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (n : Nat) :
    ReadInputs v n ↔ Continuation u size cold n := by
  rw [finite_iff u size cold n]
  constructor
  · rintro ⟨t,m,same,call⟩
    refine ⟨t,m,same,call,?_⟩
    intro atM first z
    refine ⟨?_,Cross.due_iff same atM.cold first.1⟩
    intro q
    obtain ⟨F,Z,obs,reads,only⟩ := call.original q
    have base := obs.call.result.strength.fixed
    have recd := obs.call.result.recorded
    exact ⟨F,Z,obs,reads,⟨original cold same reads,
      fun _ => keeps_iff same cold base recd⟩,only⟩
  rintro ⟨t,m,same,call,_⟩
  exact ⟨t,m,same,call⟩

#assert_proof_axioms includesAt
#assert_proof_axioms keepsAt
#assert_proof_axioms birthSame
#assert_proof_axioms original
#assert_proof_axioms keeps_iff
#assert_proof_axioms continuation_iff
#print axioms continuation_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
