import ODPointerView

/-!
A pointer log can be tied to a model address without giving the site
being decoded to the observer. The external mapping supplies only some
site whose concrete allocation and byte address match that event. Its
identity follows from uniqueness in this call's chart.
-/
namespace Q1.OccurrenceDelivery.Physical
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000

inductive Field where
  | index | weight
  deriving DecidableEq, Repr

structure Site where
  peer : Fin 8
  dst : Dest
  row : Nat
  pos : Pos
  field : Field
  deriving DecidableEq, Repr

def Located (t : Table) (p : Prefixes) (a : Raw) (s : Site) : Prop :=
  let seg := (p s.dst).atPeer s.peer
  s.row < seg.total ∧
    match s.field with
    | .index => AtIndex t a s.dst (seg.embed s.row) s.pos
    | .weight => AtWeight t a s.dst (seg.embed s.row) s.pos

private theorem indexUnique {t : Table} (sep : Separate t) {a : Raw}
    {z y : Dest} {n m : Nat} {i k : Pos}
    (h : AtIndex t a z n i) (u : AtIndex t a y m k) :
    z = y ∧ n = m ∧ i = k := by
  have left := ((index_iff sep a z n i a.word).mpr ⟨h,rfl⟩).2
  have right := ((index_iff sep a y m k a.word).mpr ⟨u,rfl⟩).2
  have eq := congrArg ByteView.Load.addr (Option.some.inj (left.symm.trans right))
  have num := congrArg (fun j => j.offset / 32) eq
  have lane := congrArg (fun j => ByteView.position j.offset) eq
  have l := ByteView.index_inverse z n i
  have r := ByteView.index_inverse y m k
  exact ⟨congrArg ByteView.Address.dst eq,l.1.symm.trans (num.trans r.1),
    l.2.symm.trans (lane.trans r.2)⟩

private theorem weightUnique {t : Table} (sep : Separate t) {a : Raw}
    {z y : Dest} {n m : Nat} {i k : Pos}
    (h : AtWeight t a z n i) (u : AtWeight t a y m k) :
    z = y ∧ n = m ∧ i = k := by
  have left := ((weight_iff sep a z n i a.word).mpr ⟨h,rfl⟩).2
  have right := ((weight_iff sep a y m k a.word).mpr ⟨u,rfl⟩).2
  have eq := congrArg ByteView.Load.addr (Option.some.inj (left.symm.trans right))
  have num := congrArg (fun j => j.offset / 16) eq
  have lane := congrArg (fun j => j.offset / 4 % 4) eq
  have l := ByteView.weight_inverse z n i
  have r := ByteView.weight_inverse y m k
  exact ⟨congrArg ByteView.Address.dst eq,l.1.symm.trans (num.trans r.1),
    Fin.ext (l.2.symm.trans (lane.trans r.2))⟩

theorem site_unique {t : Table} (sep : Separate t) {p : Prefixes} {a : Raw} {s b : Site}
    (x : Located t p a s) (y : Located t p a b) : s = b := by
  obtain ⟨g,z,j,i,f⟩ := s
  obtain ⟨h,r,k,u,e⟩ := b
  obtain ⟨jl,left⟩ := x
  obtain ⟨kl,right⟩ := y
  cases f <;> cases e
  · obtain ⟨rfl,eq,rfl⟩ := indexUnique sep left right
    obtain ⟨rfl,rfl⟩ := (p z).peerUnique g h jl kl eq
    rfl
  · exact False.elim ((by decide : (8 : Nat) ≠ 4)
      ((show AtIndex t a z _ i from left).2.2.1.symm.trans
       (show AtWeight t a r _ u from right).2.2.1))
  · exact False.elim ((by decide : (4 : Nat) ≠ 8)
      ((show AtWeight t a z _ i from left).2.2.1.symm.trans
       (show AtIndex t a r _ u from right).2.2.1))
  · obtain ⟨rfl,eq,rfl⟩ := weightUnique sep left right
    obtain ⟨rfl,rfl⟩ := (p z).peerUnique g h jl kl eq
    rfl

/-- A bridge may be phrased as a predicate about an arbitrary site,
including the expected *address* in a separate machine. This theorem
does not require any preselected source identity or writer. -/
theorem classify {t : Table} (sep : Separate t) {p : Prefixes}
    {a b : Raw} {g : Fin 8} {z : Dest} {j : Nat} {i : Pos} {e : Int} {w : Nat}
    (decoded : readPair t p a b = some (g,z,j,i,e,w))
    {P Q : Site → Prop} (ia : ∃ s, Located t p a s ∧ P s)
    (wb : ∃ s, Located t p b s ∧ Q s) :
    P ⟨g,z,j,i,.index⟩ ∧ Q ⟨g,z,j,i,.weight⟩ := by
  obtain ⟨lt,index,weight,_⟩ := (readPair_iff sep ..).mp decoded
  obtain ⟨x,addr,px⟩ := ia
  obtain ⟨y,loc,qy⟩ := wb
  have ix : x = ⟨g,z,j,i,.index⟩ := site_unique sep addr ⟨lt,index⟩
  have wy : y = ⟨g,z,j,i,.weight⟩ := site_unique sep loc ⟨lt,weight⟩
  exact ⟨ix ▸ px,wy ▸ qy⟩

end Q1.OccurrenceDelivery.Physical
