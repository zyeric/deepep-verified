import ODChannelPlacement
import ODRawSite

/-!
The location test is independent of both word values. Replacing words
with zeros inside addressPair is used only to ignore them for site
classification. The actual pair decoder always reads the recorded words.
-/
namespace Q1.OccurrenceDelivery.Physical
open ByteView (idxAt wtAt)
set_option maxHeartbeats 2200000

abbrev Coordinate := Fin 8 × Dest × Nat × Pos

def addressPair (table : Table) (p : Prefixes) (a b : Raw) : Option Coordinate :=
  (readPair table p {a with word := 0} {b with word := 0}).map
    fun (g,z,j,i,_,_) => (g,z,j,i)

variable {table : Table} {p : Prefixes} {a b : Raw} {g : Fin 8} {z : Dest} {j : Nat} {i : Pos}

theorem addressPair_iff (sep : Separate table) :
    addressPair table p a b = some (g,z,j,i) ↔
      j < ((p z).atPeer g).total ∧
      AtIndex table a z (((p z).atPeer g).embed j) i ∧
      AtWeight table b z (((p z).atPeer g).embed j) i := by
  constructor
  · intro same
    obtain ⟨⟨u,v,n,k,e,w⟩,hit,out⟩ := Option.map_eq_some_iff.mp same
    simp only [Prod.mk.injEq] at out
    obtain ⟨rfl,rfl,rfl,rfl⟩ := out
    obtain ⟨lt,idx,wt,_⟩ := (readPair_iff sep ..).mp hit
    exact ⟨lt,idx,wt⟩
  · rintro ⟨lt,idx,wt⟩
    apply Option.map_eq_some_iff.mpr
    refine ⟨(g,z,j,i,0,0),?_,rfl⟩
    exact (readPair_iff sep ..).mpr ⟨lt,idx,wt,
      (by decide : 0 < 18446744073709551616),(by decide : 0 < 4294967296),
      (by decide : ByteView.signed64 0 = 0),rfl⟩

theorem addressPair_of_read (sep : Separate table) {e : Int} {w : Nat}
    (hit : readPair table p a b = some (g,z,j,i,e,w)) :
    addressPair table p a b = some (g,z,j,i) := by
  obtain ⟨lt,idx,wt,_⟩ := (readPair_iff sep ..).mp hit
  exact (addressPair_iff sep).mpr ⟨lt,idx,wt⟩

theorem classifyAt (sep : Separate table)
    (align : addressPair table p a b = some (g,z,j,i))
    {P Q : Site → Prop} (ia : ∃ s, Located table p a s ∧ P s)
    (wb : ∃ s, Located table p b s ∧ Q s) :
    P ⟨g,z,j,i,.index⟩ ∧ Q ⟨g,z,j,i,.weight⟩ := by
  obtain ⟨lt,idx,wt⟩ := (addressPair_iff sep).mp align
  obtain ⟨x,h,px⟩ := ia
  obtain ⟨y,k,qy⟩ := wb
  have ix : x = ⟨g,z,j,i,.index⟩ := site_unique sep h ⟨lt,idx⟩
  have wy : y = ⟨g,z,j,i,.weight⟩ := site_unique sep k ⟨lt,wt⟩
  exact ⟨ix ▸ px,wy ▸ qy⟩

/-- The second decoder uses the local row index and the original words.
The elementary chart is unchanged when the peer has two separated ranges. -/
theorem projected_iff (sep : Separate table)
    (align : addressPair table p a b = some (g,z,j,i)) (e : Int) (bits : Nat) :
    readPair table p a b = some (g,z,j,i,e,bits) ↔
      ByteView.decode ⟨idxAt z j i,a.word⟩ ⟨wtAt z j i,b.word⟩ = some (z,j,i,e,bits) := by
  obtain ⟨lt,idx,wt⟩ := (addressPair_iff sep).mp align
  rw [readPair_iff sep,ByteView.decode_iff]
  simp only [lt,idx,wt,true_and]

/-- Address equations for the two independent output tensors. Only the
pre-shuffle source offset and the local receive counter determine n. -/
def Touch (table : Table) (a b : Raw) (z : Dest) (n : Nat) (i : Pos) : Prop :=
  a.call = table.call ∧ b.call = table.call ∧
  a.space = table.space z ∧ b.space = table.space z ∧
  a.size = 8 ∧ b.size = 4 ∧
  a.ptr = table.base (z,.idx) + (n*4+i.val)*8 ∧
  b.ptr = table.base (z,.weight) + (n*4+i.val)*4

theorem fromTouch (sep : Separate table) (room : (p z).before 16 ≤ table.rows z)
    {s : Src} {start used : Nat}
    (seen : Placement (p z) g s j start used)
    (trace : Touch table a b z ((p z).startAt (sourceRank s g) + start + used) i) :
    addressPair table p a b = some (g,z,j,i) := by
  rw [← seen.row] at trace
  obtain ⟨ca,cb,sa,sb,wa,wb,ia,ib⟩ := trace
  have lt := Nat.lt_of_lt_of_le (Segments.fits ((p z).valid g) seen.inside) room
  refine (addressPair_iff sep).mpr ⟨seen.inside,⟨ca,sa,wa,lt,?_⟩,⟨cb,sb,wb,lt,?_⟩⟩
  · omega
  · omega

end Q1.OccurrenceDelivery.Physical
