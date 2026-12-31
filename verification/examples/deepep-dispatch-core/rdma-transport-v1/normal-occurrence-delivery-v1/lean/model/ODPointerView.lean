import ODRawAddress
import ODPeerRows

/-!
Recover both the NVL peer and its native row from the physical output
row. Only the returned words, raw addresses, sizes, live allocation
table and the same call's per-rank prefix table enter the decoder.
-/
namespace Q1.OccurrenceDelivery.Physical
open ByteView (Tensor signed64 Cell)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

def alignment : Tensor → Nat
  | .hidden => 16
  | .header => 8
  | .idx => 8
  | .weight => 4

/-- The strict int bound also permits incrementing the last lane offset.
These are sufficient conditions for this part of the host chart only. -/
structure Sound (t : Table) : Prop where
  separate : Separate t
  alignmentOK : ∀ r : Region, t.base r % alignment r.2 = 0
  spaceOK : ∀ r : Region, stop t r ≤ 18446744073709551616
  rowOK : ∀ z, t.rows z < 2147483648

theorem limits {t : Table} (valid : Sound t) {a b : Raw} {z : Dest} {j : Nat} {i : Pos}
    (ia : AtIndex t a z j i) (wb : AtWeight t b z j i) :
    a.ptr % 8 = 0 ∧ b.ptr % 4 = 0 ∧
    a.ptr + 8 ≤ 18446744073709551616 ∧ b.ptr + 4 ≤ 18446744073709551616 ∧
    j + 1 < 2147483648 ∧ 4*j+i.val < 9223372036854775808 := by
  obtain ⟨_,_,_,range,ip⟩ := ia
  obtain ⟨_,_,_,_,wp⟩ := wb
  have ia := valid.alignmentOK (z,.idx)
  have wa := valid.alignmentOK (z,.weight)
  have il := valid.spaceOK (z,.idx)
  have wl := valid.spaceOK (z,.weight)
  have n := valid.rowOK z
  simp only [alignment,stop,stride] at ia wa il wl
  omega

def Prefix.pick (p : Prefix) (n : Nat) : Option (Fin 8 × Nat) :=
  (List.finRange 8).findSome? fun g => ((p.atPeer g).recover n).map fun j => (g,j)

private theorem pick_only {p : Prefix} {n j : Nat} {g : Fin 8} (eq : p.pick n = some (g,j)) :
    j < (p.atPeer g).total ∧ n = (p.atPeer g).embed j := by
  obtain ⟨_,a,_,_,ok,_⟩ := List.findSome?_eq_some_iff.mp eq
  obtain ⟨k,addr,e⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact (Segments.recover_iff (p.valid a) n k).mp addr

theorem Prefix.pick_iff (p : Prefix) (n : Nat) (g : Fin 8) (j : Nat) :
    p.pick n = some (g,j) ↔ j < (p.atPeer g).total ∧ n = (p.atPeer g).embed j := by
  refine ⟨pick_only,?_⟩
  intro known
  cases eq : p.pick n with
  | none =>
    have off := List.findSome?_eq_none_iff.mp eq g (List.mem_finRange _)
    have hit := (Segments.recover_iff (p.valid g) n j).mpr known
    rw [hit] at off
    contradiction
  | some y =>
    obtain ⟨a,k⟩ := y
    obtain ⟨lt,atK⟩ := pick_only eq
    obtain ⟨rfl,rfl⟩ := p.peerUnique a g lt known.1 (atK.symm.trans known.2)
    rfl

abbrev Prefixes := Dest → Prefix

/-- The returned row is local to a single peer. Global source token
ordinal is deliberately absent. -/
def readPair (t : Table) (p : Prefixes) (a b : Raw) : Option (Fin 8 × Cell) :=
  (pair t a b).bind fun (z,n,i,e,w) =>
    ((p z).pick n).map fun (g,j) => (g,z,j,i,e,w)

theorem readPair_iff {t : Table} (sep : Separate t) (p : Prefixes)
    (a b : Raw) (g : Fin 8) (z : Dest) (j : Nat) (i : Pos) (e : Int) (bits : Nat) :
    readPair t p a b = some (g,z,j,i,e,bits) ↔
      j < ((p z).atPeer g).total ∧
      AtIndex t a z (((p z).atPeer g).embed j) i ∧
      AtWeight t b z (((p z).atPeer g).embed j) i ∧
      a.word < 18446744073709551616 ∧ b.word < 4294967296 ∧
      signed64 a.word = e ∧ b.word = bits := by
  constructor
  · intro eq
    obtain ⟨⟨y,n,k,h,w⟩,fields,found⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨⟨u,v⟩,pick,out⟩ := Option.map_eq_some_iff.mp found
    simp only [Prod.mk.injEq] at out
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := out
    obtain ⟨lt,rfl⟩ := ((p y).pick_iff n u v).mp pick
    exact ⟨lt,(pair_iff sep ..).mp fields⟩
  · rintro ⟨lt,fields⟩
    have chosen := ((p z).pick_iff (((p z).atPeer g).embed j) g j).mpr ⟨lt,rfl⟩
    have words := (pair_iff sep a b z _ i e bits).mpr fields
    simp only [readPair,words,Option.bind_some,chosen,Option.map_some]

/-- The two byte slices are independent. Their first byte has offset
zero in each load-relative trace. A pointer chart is applied before a
word is interpreted as a field. -/
def bytePair (t : Table) (p : Prefixes) (a b : Raw)
    (idx wt : Nat → ByteView.Byte) : Option (Fin 8 × Cell) :=
  readPair t p {a with word := ByteView.le64 idx 0} {b with word := ByteView.le32 wt 0}

theorem bytePair_iff {t : Table} (sep : Separate t) (p : Prefixes)
    (a b : Raw) (idx wt : Nat → ByteView.Byte)
    (g : Fin 8) (z : Dest) (j : Nat) (i : Pos) (e : Int) (bits : Nat) :
    bytePair t p a b idx wt = some (g,z,j,i,e,bits) ↔
      j < ((p z).atPeer g).total ∧
      AtIndex t a z (((p z).atPeer g).embed j) i ∧
      AtWeight t b z (((p z).atPeer g).embed j) i ∧
      signed64 (ByteView.le64 idx 0) = e ∧ ByteView.le32 wt 0 = bits := by
  rw [bytePair,readPair_iff sep]
  simp only [AtIndex,AtWeight,ByteView.le64_lt,ByteView.le32_lt,true_and]

end Q1.OccurrenceDelivery.Physical
