import ODSignTables
import ODCountsFromLayout

/-!
The decoder takes the two actual addresses, a live tensor allocation
table and snapshots of distributed head signs. It builds the source
offsets by counting those signs. There is no expected-key argument,
launch, channel directory, packet metadata or prefix input.
-/
namespace Q1.Progress.Output.ReceiveKey.Bit
open Q1.OccurrenceDelivery (Dest Pos)
open Q1.OccurrenceDelivery.ByteView (Byte)
open Q1.OccurrenceDelivery.Physical (Table Raw Prefix Prefixes Separate Touch addressPair)
open Q1.OccurrenceDelivery.LayoutSource
set_option maxRecDepth 65536
set_option maxHeartbeats 5100000

structure Capture where
  tokens : Dest → Nat
  rdma : Dest → Nat → Byte
  nvl : Dest → Nat → Byte

def Capture.peer (c : Capture) (d : D) (g : Fin 8) : Tables where
  length s := c.tokens (s,g)
  sender s := c.rdma (s,g)
  reader := c.nvl (d,g)

def Capture.count (c : Capture) (z : Dest) : Budget.Count :=
  fun s g => ((c.peer z.1 g).selected z.1 z.2 s).length

def Capture.prefixes (c : Capture) : Prefixes :=
  fun z => ⟨Budget.prior (c.count z),rfl,fun i j le _ => Budget.prior_mono _ i j le⟩

def bySigns (c : Capture) (table : Table) (a b : Raw) :
    Option (Fin 8 × Dest × Nat × Pos × Key) :=
  (addressPair table c.prefixes a b).bind fun (g,z,j,i) =>
    ((c.peer z.1 g).rows z.1 z.2)[j]?.map fun key => (g,z,j,i,key)

variable {c : Capture} {B : Launch} {d : D} {r : R} {g : Fin 8}
    {v : Pair.Trace B} {m : Nat} {e : Item} {a b : Raw} {i : Pos} {table : Table}

theorem signCounts (h : Signs (c.peer d g) B d r) :
    Counts (c.prefixes (d,r)) g B d r := by
  have size (s : S) :
      (c.prefixes (d,r)).count (8*s.val+g.val) = (sourceKeys B d r s).length := by
    change Budget.prior (c.count (d,r)) (8*s.val+g.val+1) -
      Budget.prior (c.count (d,r)) (8*s.val+g.val) = _
    rw [Budget.prior_count]
    exact congrArg List.length (h.selected s)
  have first := size 0
  simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add] at first
  exact ⟨first,size 1⟩

theorem observedKey (h : Signs (c.peer d g) B d r) (row : Actual v d r m e)
    (address : addressPair table c.prefixes a b = some (g,(d,r),e.row B d r,i)) :
    bySigns c table a b = some (g,(d,r),e.row B d r,i,e.key B) := by
  rw [bySigns,address,Option.bind_some]
  change (((c.peer d g).rows d r)[e.row B d r]?).map _ = _
  rw [h.rows,row.source]
  rfl

theorem atRawPointers (h : Signs (c.peer d g) B d r) (row : Actual v d r m e)
    (sep : Separate table) (room : (c.prefixes (d,r)).before 16 ≤ table.rows (d,r))
    (touch : Touch table a b (d,r) (globalRow (c.prefixes (d,r)) g B d r e) i) :
    bySigns c table a b = some (g,(d,r),e.row B d r,i,e.key B) :=
  observedKey h row (actualAddress row (signCounts h) sep room touch)

theorem sameCounts {bs : Budget.World} {total : Nat}
    {raws : Fin 8 → Flat.Raw} {allB : Fin 8 → Launch}
    (cons : ∀ peer, Channel.Consumes (bs peer) (raws peer) total (allB peer))
    (signs : ∀ peer, Signs (c.peer d peer) (allB peer) d r) :
    SamePrefix (c.prefixes (d,r)) (Budget.rows bs (total/16) d r) := by
  have eq : c.count (d,r) = Budget.rows bs (total/16) d r := by
    funext s peer
    exact (congrArg List.length ((signs peer).selected s)).trans (flatCount (cons peer) s d r)
  intro n hn
  change Budget.prior (c.count (d,r)) n = _
  rw [eq,Budget.loop_eq _ _ hn]

#assert_proof_axioms signCounts
#assert_proof_axioms observedKey
#assert_proof_axioms atRawPointers
#assert_proof_axioms sameCounts
end Q1.Progress.Output.ReceiveKey.Bit
