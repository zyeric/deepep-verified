import NWSerial
import NWLog
import EVSignalBounds

/-! A comparison may add arbitrary causes. The only causes tested in
this bound are from positive strict writes of the very word being read
to its active acquire. No test inspects candidate RF or loaded values. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open EveningC (Read)
open Pulse (Node Writes Reads clock key source)
open Definite (Signals)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {T : Execution (Carrier z p ⊕ Node) Nat} {X : Execution Node Nat} {a b r : Node}

local notation "cutP" => _root_.W2.Mask.program (code z p H) (slice z p k)
local notation "part" x:arg i:arg => _root_.W2.Mask.execution x (slice z p i)
local notation "prog" i:arg => _root_.W2.Mask.program (code z p H) (slice z p i)

theorem capOfRead (log : Poll.Tape v n X) (ok : Consistent cutP T)
    (stable : Stable v n k T) (rd : Reads v n r) (seen : clock r ≤ k)
    (got : T.readValue (.inr r) = Pulse.number v r)
    (wr : Writes v n a) (loc : key a = key r) (pos : 0 < clock a)
    (live : clock a ≤ k) (edge : T.cause (.inr a) (.inr r)) : X.cause a r := by
  have read := (restoreAt rd seen ok).mpr got
  apply (log.positive wr rd loc pos).mpr
  apply Nat.le_of_not_gt
  intro lt
  have front := Pulse.atCut h.words k r ⟨seen,.inr rd⟩ (Pulse.rd.mpr rd)
  obtain ⟨old,same,_⟩ := Pulse.backed h.words rd
  apply ok.noOlderSource read.read edge
  rw [read.source]
  exact ((stable_iff ok).mp stable _ _).mpr
    ⟨front,⟨live,.inl wr⟩,old,wr,same.trans loc.symm,lt⟩

/-- In a cut-only graph, arbitrary additional causes need not be live.
The converse therefore asks only about live version endpoints. -/
def LocalCap {A : Type} (v : Pair.Trace B) (n k : Nat)
    (X : Execution Node Nat) (Z : Execution (A ⊕ Node) Nat) :=
  ∀ r, Reads v n r → clock r ≤ k → ∀ a, Writes v n a → key a = key r →
    0 < clock a → clock a ≤ k → Z.cause (.inr a) (.inr r) → X.cause a r

theorem readOfCap (log : Poll.Tape v n X) (ok : Consistent cutP T)
    (stable : Stable v n k T) (sig : Signals v n k T) (rd : Reads v n r)
    (seen : clock r ≤ k)
    (cap : ∀ a, Writes v n a → key a = key r → 0 < clock a → clock a ≤ k →
      T.cause (.inr a) (.inr r) → X.cause a r) :
    Read cutP T (.inr r) (.inr (source v r)) (Pulse.number v r) := by
  rcases fromSignal ok stable sig rd seen with rf | ⟨w,_,live,wr,loc,edge,later,_⟩
  · apply (restoreAt rd seen ok).mpr
    have typed : (cutP).access (.inr r) = .read :=
      _root_.W2.Mask.rd.mpr ⟨⟨seen,.inr rd⟩,Pulse.rd.mpr rd⟩
    have val := ok.valueAgreement typed
    rw [rf] at val
    exact val.trans (Pulse.backed h.words rd).2.2.1.symm
  have arrived := cap w wr loc (Nat.lt_of_le_of_lt (Nat.zero_le _) later) live.1 edge
  exact False.elim (Nat.not_lt_of_ge ((log.anchor rd).2.2.2.2 w wr loc arrived) later)

theorem cap_iff (log : Poll.Tape v n X) (ok : Consistent cutP T)
    (stable : Stable v n k T) :
    Observed v n k T ↔ Signals v n k T ∧ LocalCap v n k X T := by
  constructor
  · intro obs
    exact ⟨Definite.seenSignals ok obs,fun r rd seen _ =>
      capOfRead log ok stable rd seen (obs r rd seen)⟩
  rintro ⟨sig,cap⟩ r rd seen
  exact (readOfCap log ok stable sig rd seen (cap r rd seen)).loaded

theorem table_iff (ok : Consistent cutP T) :
    Observed v n k T ↔
    ∀ r w a, Read cutP T (.inr r) w a ↔ Reads v n r ∧ clock r ≤ k ∧
      w = .inr (source v r) ∧ a = Pulse.number v r := by
  constructor
  · intro obs r w a
    constructor
    · intro hit
      obtain ⟨live,typed⟩ := _root_.W2.Mask.rd.mp hit.read
      have rd : Reads v n r := Pulse.rd.mp typed
      have seen : clock r ≤ k := live.1
      have good := (restoreAt rd seen ok).mpr (obs _ rd seen)
      exact ⟨rd,seen,hit.source.symm.trans good.source,hit.loaded.symm.trans good.loaded⟩
    rintro ⟨rd,seen,rfl,rfl⟩
    exact (restoreAt rd seen ok).mpr (obs _ rd seen)
  intro all r rd seen
  exact ((all r _ _).mpr ⟨rd,seen,rfl,rfl⟩).loaded

#assert_proof_axioms capOfRead
#assert_proof_axioms readOfCap
#assert_proof_axioms cap_iff
#assert_proof_axioms table_iff
#print axioms cap_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
