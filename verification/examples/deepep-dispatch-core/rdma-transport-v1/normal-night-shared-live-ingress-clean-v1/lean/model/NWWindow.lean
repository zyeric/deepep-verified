import NWLimit
import EVWordActual

/-! First activation is sufficient. The full graph is not required to
reflect any unrelated extra cause. Only strictly previous, positive
releases of this load's own word are checked. -/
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

def Window {A : Type} (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat)
    (Z : Execution (A ⊕ Node) Nat) :=
  ∀ r, Reads v n r → ∀ a, Writes v n a → key a = key r →
    0 < clock a → clock a < clock r → Z.cause (.inr a) (.inr r) → X.cause a r

theorem stableAt (cuts : ∀ i, Consistent (prog i) (part T i))
    (order : Unswapped v n n T) (i : Nat) : Stable v n i (part T i) := by
  apply (unswapped_iff (cuts i)).mp
  intro a b adj _ rev
  exact order a b adj (Poll.writeAt.mp adj.2.1).1 rev.2.2

theorem window_iff (log : Poll.Tape v n X)
    (cuts : ∀ i, Consistent (prog i) (part T i))
    (order : Unswapped v n n T) (signal : ∀ i, Signals v n i (part T i)) :
    (∀ i, Observed v n i (part T i)) ↔ Window v n X T := by
  constructor
  · intro each r rd a wr loc pos lt edge
    have cap := ((cap_iff log (cuts (clock r))
      (stableAt cuts order _)).mp (each (clock r))).2
    exact cap r rd (Nat.le_refl _) a wr loc pos (Nat.le_of_lt lt)
      ⟨⟨Nat.le_of_lt lt,.inl wr⟩,⟨Nat.le_refl _,.inr rd⟩,edge⟩
  intro local0 _ r rd _
  have now := cuts (clock r)
  have read := readOfCap log now (stableAt cuts order _) (signal _)
    rd (Nat.le_refl _) (fun a wr loc pos le edge =>
      local0 _ rd a wr loc pos (Pulse.beforeRequest wr rd loc le).1 edge.2.2)
  exact read.loaded

theorem windowsTable (log : Poll.Tape v n X)
    (cuts : ∀ i, Consistent (prog i) (part T i))
    (order : Unswapped v n n T) (signal : ∀ i, Signals v n i (part T i)) :
    Window v n X T ↔ ∀ i r w a,
      Read (prog i) (part T i) (.inr r) w a ↔ Reads v n r ∧ clock r ≤ i ∧
        w = .inr (source v r) ∧ a = Pulse.number v r :=
  (window_iff log cuts order signal).symm.trans
    (forall_congr' fun i => table_iff (cuts i))

#assert_proof_axioms stableAt
#assert_proof_axioms window_iff
#assert_proof_axioms windowsTable
#print axioms windowsTable
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
