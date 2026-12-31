import ODJoinIndex
import ODByteView

/-!
Receiver observations keep destination, TopK lane, local ID and weight
bits. The decoder has no input token, source table or expected value.
The two permutations below count equal outputs separately.
-/
namespace Q1.OccurrenceDelivery.SourceCall

structure View where
  dst : Dest
  pos : Pos
  localExpert : Nat
  weightBits : Nat
  deriving DecidableEq, Repr

def project (w : Wire) : View := ⟨w.dst,w.pos,w.localExpert,w.weightBits⟩
def global (l : Layout) (a : View) : Pos × Nat × Nat :=
  (a.pos,l.lo a.dst + a.localExpert,a.weightBits)
def strip (e : Entry) : Pos × Nat × Nat := (e.pos,e.expert,e.weightBits)

/-- A malformed pair is rejected by decode. A negative index does not
emit a valid entry. The caller proves successful decoding for every
position before using this list, including the positions it drops. -/
def inspectPair (a b : ByteView.Load) : Option View :=
  (ByteView.decode a b).bind fun (z,_,i,n,w) =>
    if 0 ≤ n then some ⟨z,i,n.toNat,w⟩ else none

def scan (idx wt : Pos → ByteView.Load) : List View :=
  (List.finRange 4).filterMap fun i => inspectPair (idx i) (wt i)

variable {r : Row} {j : Nat} {i : Pos} {a b : ByteView.Load}

theorem inspect_eq (seen : ByteView.decode a b =
    some (r.dst,j,i,r.idx i,r.weightBits i)) :
    inspectPair a b = (r.atPos i).map project := by
  rw [inspectPair,seen]
  change (if 0 ≤ r.idx i then some (View.mk r.dst i (r.idx i).toNat (r.weightBits i)) else none) = _
  unfold Row.atPos
  split <;> rfl

theorem scan_eq {idx wt : Pos → ByteView.Load}
    (seen : ∀ i, ByteView.decode (idx i) (wt i) = some (r.dst,j,i,r.idx i,r.weightBits i)) :
    scan idx wt = r.expand.map project := by
  rw [scan,Row.expand,List.map_filterMap]
  exact congrArg (fun f => (List.finRange 4).filterMap f)
    (funext fun i => inspect_eq (r := r) (seen i))

variable {u : Batch} {l : Layout} {rows : List Row} {e : Entry} {p : Nat}

theorem exactPosition (c : Cell l rows e p r)
    (seen : ByteView.decode a b =
      some (r.dst,j,e.pos,r.idx e.pos,r.weightBits e.pos)) :
    inspectPair a b = some (project (encode l e)) := by
  rw [inspect_eq (r := r) seen,c.2.2.1]
  rfl

/-- The comparison to sent is a conclusion. No source index can
be reconstructed from these tuples alone by this argument. -/
structure Matched (u : Batch) (l : Layout) (xs : List View) : Prop where
  localIDs : xs.Perm ((sent u).map fun x => project (encode l x))
  globalIDs : (xs.map (global l)).Perm ((sent u).map strip)
  count : xs.length = (sent u).length

theorem compareViews {xs : List View}
    (same : xs = (received rows).map project) (d : Delivery u l rows) :
    Matched u l xs := by
  subst xs
  have perm := d.tagged.map project
  rw [List.map_map] at perm
  refine ⟨perm,?_,perm.length_eq.trans (List.length_map _)⟩
  apply (perm.map (global l)).trans
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro x mem
  exact congrArg strip (d.leftInv x mem)

#print axioms inspect_eq
#print axioms scan_eq
#print axioms exactPosition
#print axioms compareViews
end Q1.OccurrenceDelivery.SourceCall
