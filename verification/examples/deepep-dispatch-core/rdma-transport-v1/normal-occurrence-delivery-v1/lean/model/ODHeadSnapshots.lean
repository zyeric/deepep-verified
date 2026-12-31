import ODRowHead
import ODHeadGrid

/-!
The caller supplies independently observed sender and forwarder arrays.
Coordinates are chosen with the raw output addresses, the global prefix
and channel boundaries. Only then are the saved columns read. These are
additional observations, never fields of a transport packet.
-/
namespace Q1.Progress.Output.ReceiveKey
open Q1.OccurrenceDelivery (Src Dest Pos)
open Q1.OccurrenceDelivery.Physical
open Q1.OccurrenceDelivery.ByteView (Byte le32)
open Q1.OccurrenceDelivery.HeadGrid (column senderOffset readerOffset)
set_option maxHeartbeats 5300000
set_option maxRecDepth 32768

structure Snapshot where
  first : Nat
  tokens : Nat
  base : Nat
  tickets : Nat
  sender : Nat → Byte
  reader : Nat → Byte

def Snapshot.asColumns (a : Snapshot) (d : D) (r : R) : Columns where
  first := a.first
  tokens := a.tokens
  tickets := a.tickets
  sender := column a.sender (senderOffset d a.first) a.tokens
  reader := column a.reader (readerOffset r a.base) a.tickets

def ByteHit (bytes : Nat → Byte) (off : Nat → Nat) (rank pos : Nat) :=
  rank < 2147483648 ∧ le32 bytes (off pos) = rank ∧ ∀ j, j < pos → le32 bytes (off j) ≠ rank

theorem atOffset {n i : Nat} (lt : i < n) (bytes : Nat → Byte) (off : Nat → Nat) (q : Nat) :
    NormalCombine.select (column bytes off n) i = some q ↔
      le32 bytes (off i) = q ∧ q < 2147483648 := by
  rw [NormalCombine.select,Q1.OccurrenceDelivery.HeadGrid.column_eq lt]
  exact Q1.OccurrenceDelivery.HeadGrid.select_iff bytes (off i) q

theorem firstAtOffset {n i : Nat} (lt : i < n) (bytes : Nat → Byte) (off : Nat → Nat)
    (q : Nat) : FirstHit (column bytes off n) q i ↔ ByteHit bytes off q i := by
  rw [FirstHit,atOffset lt]
  constructor
  · rintro ⟨⟨eq,bound⟩,earlier⟩
    exact ⟨bound,eq,fun j hj same =>
      earlier j hj ((atOffset (Nat.lt_trans hj lt) ..).mpr ⟨same,bound⟩)⟩
  · rintro ⟨bound,eq,earlier⟩
    exact ⟨⟨eq,bound⟩,fun j hj yes =>
      earlier j hj (((atOffset (Nat.lt_trans hj lt) ..).mp yes).1)⟩

/-- head g z has the two channel boundaries and the sender/forwarder
views for that peer and destination. The index and weight words in a,b
are not needed to recover provenance via this additional information. -/
def readKey (table : Table) (p : Prefixes) (head : Fin 8 → Dest → Directory)
    (a b : Raw) : Option (Src × D × Nat × Nat) :=
  (addressPair table p a b).bind fun (g,z,j,_) =>
    fromLocalRow ((p z).atPeer g) (head g z) j

variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {m : Nat} {e : Item}
    {g : Fin 8} {table : Table} {p : Prefixes} {a b : Raw} {i : Pos}
    {head : Fin 8 → Dest → Directory}

local notation "pre" => p (d,r)
local notation "dir" => head g (d,r)
local notation "col" => Directory.columns dir e.source e.point.channel
local notation "A" => B.slice e.point.channel

theorem keyAtAddress (row : Actual v d r m e)
    (sizes : Counts pre g B d r) (sep : Separate table) (room : (pre).before 16 ≤ table.rows (d,r))
    (tr : Touch table a b (d,r) (globalRow pre g B d r e) i) :
    readKey table p head a b =
      fromGlobalRow ((pre).atPeer g) dir (globalRow pre g B d r e) := by
  have plan := actualPlacement row sizes
  have inv : ((pre).atPeer g).recover (globalRow pre g B d r e) = some (e.row B d r) :=
    (Segments.recover_iff ((pre).valid g) ..).mpr ⟨plan.inside,plan.row.symm⟩
  have pos := actualAddress row sizes sep room tr
  rw [readKey,pos,fromGlobalRow,inv,Option.bind_some,Option.bind_some]

theorem keyAtAddress_iff (row : Actual v d r m e)
    (sizes : Counts pre g B d r) (sep : Separate table) (room : (pre).before 16 ≤ table.rows (d,r))
    (tr : Touch table a b (d,r) (globalRow pre g B d r e) i)
    (boundary : (dir).boundary e.source = (B.slice 0).rowCount d r e.source)
    (shape : (col).Shape A d e.source) (snap : Snapshot) (binding : col = snap.asColumns d r) :
    readKey table p head a b = some (e.source,e.point.channel,e.ticket,(e.key B).2) ↔
      ByteHit snap.reader (readerOffset r snap.base) (used B d r e) e.ticket ∧
      ByteHit snap.sender (senderOffset d snap.first) e.ticket e.token := by
  have rs : e.ticket < snap.tickets := by
    have bound : e.ticket < (A).total d e.source := row.locate ▸ (A).ticket_lt row.member
    rw [binding] at shape
    exact Nat.lt_of_lt_of_eq bound shape.2.2.symm
  have ts : e.token < snap.tokens := by
    have bound := (((A).mem d e.source e.token).mp row.member).1
    rw [binding] at shape
    exact Nat.lt_of_lt_of_eq bound shape.2.1.symm
  rw [keyAtAddress row sizes sep room tr,fromRow_iff row sizes boundary shape,binding]
  exact and_congr (firstAtOffset rs ..) (firstAtOffset ts ..)

theorem keyAtAddressOfColumns (row : Actual v d r m e)
    (sizes : Counts pre g B d r) (sep : Separate table) (room : (pre).before 16 ≤ table.rows (d,r))
    (tr : Touch table a b (d,r) (globalRow pre g B d r e) i)
    (boundary : (dir).boundary e.source = (B.slice 0).rowCount d r e.source)
    (shape : (col).Shape A d e.source)
    (sender : ∀ t, t < (A).count e.source →
      NormalCombine.select (col).sender t = Inverse.first A d e.source t)
    (reader : ∀ q, q < (A).total d e.source →
      NormalCombine.select (col).reader q = Inverse.second A d r e.source q) :
    readKey table p head a b = some (e.source,e.point.channel,e.ticket,(e.key B).2) := by
  rw [keyAtAddress row sizes sep room tr]
  exact fromRowOfColumns row sizes boundary shape sender reader

#assert_proof_axioms atOffset
#assert_proof_axioms firstAtOffset
#assert_proof_axioms keyAtAddress
#assert_proof_axioms keyAtAddress_iff
#assert_proof_axioms keyAtAddressOfColumns
end Q1.Progress.Output.ReceiveKey
