import ODNativePosition
import ODHeadConditions

/-!
Invert an observed output row using two channel boundaries and selected
columns of saved heads. The decoder has no token table, trace or launch
as an input. The audit later relates its bounds to the same Actual item.
-/
namespace Q1.Progress.Output.ReceiveKey
open Q1.OccurrenceDelivery (Src)
open Q1.OccurrenceDelivery.Physical
set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

def partitionAt (boundary j : Nat) : Fin 2 × Nat :=
  if j < boundary then (0,j) else (1,j-boundary)

theorem partitionAt_eq (s : Fin 2) (boundary j k : Nat)
    (offset : j = (if s = 0 then 0 else boundary) + k)
    (low : s = 0 → k < boundary) : partitionAt boundary j = (s,k) := by
  rcases two s with eq|eq
  · subst s
    rw [offset,ite_eq_left rfl,Nat.zero_add,partitionAt,ite_eq_left (low rfl)]
  · subst s
    rw [offset,ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),partitionAt,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right boundary k)),Nat.add_sub_cancel_left]

/-- Channel-local views. The sender and forwarder need not share a
physical array. first is the starting input token of this slice. -/
structure Columns where
  first : Nat
  tokens : Nat
  tickets : Nat
  sender : List Int
  reader : List Int

structure Directory where
  boundary : Src → Nat
  columns : Src → D → Columns

def Columns.query (cols : Columns) (rank : Nat) : Option (Nat × Nat) :=
  (inverseHead cols.tickets (NormalCombine.select cols.reader) rank).bind fun q =>
    (inverseHead cols.tokens (NormalCombine.select cols.sender) q).map
      fun t => (q,cols.first+t)

def fromLocalRow (seg : Segments) (dir : Directory) (j : Nat) : Option (Src × D × Nat × Nat) :=
  if j < seg.total then
    let (s,k) := partitionAt seg.left j
    let (c,rank) := partitionAt (dir.boundary s) k
    ((dir.columns s c).query rank).map fun pair => (s,c,pair)
  else none

def fromGlobalRow (seg : Segments) (dir : Directory) (n : Nat) :=
  (seg.recover n).bind (fromLocalRow seg dir)

def Columns.Shape (cols : Columns) (a : Input) (d : D) (s : S) : Prop :=
  cols.first = a.first s ∧ cols.tokens = a.count s ∧ cols.tickets = a.total d s

theorem shapeQuery {B : Launch} {d c : D} {s : S} {cols : Columns}
    (shape : cols.Shape (B.slice c) d s) (rank : Nat) :
    cols.query rank = savedPair B d c s cols.sender cols.reader rank := by
  rw [Columns.query,shape.1,shape.2.1,shape.2.2,savedPair]
  cases inverseHead ((B.slice c).total d s) (NormalCombine.select cols.reader) rank with
  | none => rfl
  | some q =>
    simp only [Option.bind_some,absoluteFromHead,Option.map_map,Function.comp_def]

variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {m : Nat} {e : Item}
    {p : Q1.OccurrenceDelivery.Physical.Prefix} {g : Fin 8} {dir : Directory}

theorem used_lt (row : Actual v d r m e) :
    used B d r e < (B.slice e.point.channel).rowCount d r e.source := by
  let a := B.slice e.point.channel
  have bit : (a.flags e.source d e.token).testBit r.val = true :=
    (a.routed r row.member).symm.trans (by rw [row.locate]; exact row.action.hit)
  have placing := selectAt ((a.mem d e.source e.token).mp row.member).1 bit
  rw [used,rank row.member row.locate r,Output.size]
  exact (List.getElem?_eq_some_iff.mp placing).choose

theorem channelAt (row : Actual v d r m e)
    (boundary : dir.boundary e.source = (B.slice 0).rowCount d r e.source) :
    partitionAt (dir.boundary e.source) (start B d r e + used B d r e) =
      (e.point.channel,used B d r e) := by
  apply partitionAt_eq
  · rw [boundary]
    have startEq : start B d r e =
        if e.point.channel = 0 then 0 else (B.slice 0).rowCount d r e.source := by
      simp [start,Launch.words,N9.ForwarderBatch.decodePrefix,Input.encode] <;> omega
    rw [startEq]
  · intro first
    rw [boundary,← first]
    exact used_lt row

theorem sourceAtRow (row : Actual v d r m e) (sizes : Counts p g B d r) :
    partitionAt (p.atPeer g).left (e.row B d r) =
      (e.source,start B d r e + used B d r e) := by
  apply partitionAt_eq
  · have l : (p.atPeer g).left = (sourceKeys B d r 0).length := sizes.1
    rw [l,Item.row,Output.row,base,Nat.add_assoc]
    rfl
  · intro first
    have slot := (actualPlacement row sizes).slot
    have eq : sourceRank e.source g = g.val := by
      rw [first]
      simp [sourceRank]
    rw [eq] at slot
    exact slot

local notation "A" => B.slice e.point.channel
local notation "col" => dir.columns e.source e.point.channel

theorem fromRow (row : Actual v d r m e) (sizes : Counts p g B d r)
    (boundary : dir.boundary e.source = (B.slice 0).rowCount d r e.source)
    (shape : (col).Shape A d e.source) :
    fromGlobalRow (p.atPeer g) dir (globalRow p g B d r e) =
      (savedPair B d e.point.channel e.source (col).sender (col).reader (used B d r e)).map
        (fun pair => (e.source,e.point.channel,pair)) := by
  have placed := actualPlacement row sizes
  have found : (p.atPeer g).recover (globalRow p g B d r e) = some (e.row B d r) :=
    (Segments.recover_iff (p.valid g) ..).mpr ⟨placed.inside,placed.row.symm⟩
  rw [fromGlobalRow,found,Option.bind_some,fromLocalRow,ite_eq_left placed.inside,
    sourceAtRow row sizes]
  dsimp only
  rw [channelAt row boundary]
  dsimp only
  rw [shapeQuery (B := B) (c := e.point.channel) shape]

theorem fromRow_iff (row : Actual v d r m e) (sizes : Counts p g B d r)
    (boundary : dir.boundary e.source = (B.slice 0).rowCount d r e.source)
    (shape : (col).Shape A d e.source) :
    fromGlobalRow (p.atPeer g) dir (globalRow p g B d r e) =
      some (e.source,e.point.channel,e.ticket,(e.key B).2) ↔
    FirstHit (col).reader (used B d r e) e.ticket ∧ FirstHit (col).sender e.ticket e.token := by
  rw [fromRow row sizes boundary shape,Option.map_eq_some_iff]
  simp only [Prod.mk.injEq,true_and,exists_eq_right]
  exact savedPair_iff row (col).sender (col).reader

theorem fromRowOfColumns (row : Actual v d r m e) (sizes : Counts p g B d r)
    (boundary : dir.boundary e.source = (B.slice 0).rowCount d r e.source)
    (shape : (col).Shape A d e.source)
    (sender : ∀ t, t < (A).count e.source →
      NormalCombine.select (col).sender t = Inverse.first A d e.source t)
    (reader : ∀ q, q < (A).total d e.source →
      NormalCombine.select (col).reader q = Inverse.second A d r e.source q) :
    fromGlobalRow (p.atPeer g) dir (globalRow p g B d r e) =
      some (e.source,e.point.channel,e.ticket,(e.key B).2) :=
  (fromRow_iff row sizes boundary shape).mpr
    ((savedPair_iff row _ _).mp (savedPairOfColumns row _ _ sender reader))

#assert_proof_axioms partitionAt_eq
#assert_proof_axioms shapeQuery
#assert_proof_axioms used_lt
#assert_proof_axioms channelAt
#assert_proof_axioms sourceAtRow
#assert_proof_axioms fromRow
#assert_proof_axioms fromRow_iff
#assert_proof_axioms fromRowOfColumns
end Q1.Progress.Output.ReceiveKey
