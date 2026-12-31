import ODLayoutAddress
import ODLayoutTable

/-!
Source-only interface on flattened topk_idx words. The layout table
is indexed by an element offset, the same one used for the grouped
uint64 loads. No receive records, output keys or proposed masks enter
this computation. Only equality of the live input words is required.
-/
namespace Q1.OccurrenceDelivery.LayoutSource.Flat

abbrev Raw := Src → Nat → Nat

def gather (raw : Raw) (s : Src) (t : Nat) : Pos → Nat :=
  fun k => raw s (t*4+k.val)

def Same (b : Batch) (raw : Raw) : Prop :=
  ∀ s t, t < b.length s → ∀ k : Pos, raw s (t*4+k.val) = b.idx (s,t) k

def flatten (b : Batch) : Raw :=
  fun s n => b.idx (s,n/4) ⟨n%4,Nat.mod_lt _ (by decide)⟩

theorem same_flatten (b : Batch) : Same b (flatten b) := by
  intro s t _ k
  unfold flatten
  have first : (t*4+k.val)/4 = t := by omega
  have pos : (⟨(t*4+k.val)%4,Nat.mod_lt _ (by decide)⟩ : Pos) = k := Fin.ext (by simp)
  rw [first,pos]

def staged (b : Batch) (raw : Raw) : Batch :=
  {b with idx := fun p => gather raw p.1 p.2}

def domainAt (n : Nat) : Fin 2 :=
  ⟨n%16/8,by omega⟩

def readerAt (n : Nat) : Fin 8 :=
  ⟨n%8,Nat.mod_lt _ (by decide)⟩

/-- The logical bool at a physical element index. Only live rows of
this total function are compared with actual table storage. -/
def table (raw : Raw) (total : Nat) (s : Src) (n : Nat) : Bool :=
  flag (domainAt n) (total/16) (gather raw s (n/16)) (readerAt n)

def group (raw : Raw) (total : Nat) (s : Src) (d : Fin 2) (t : Nat) : Fin (2^64) :=
  Table.load (fun r => table raw total s (t*16 + d.val*8 + r.val))

def word (raw : Raw) (total : Nat) (s : Src) (d : Fin 2) (t : Nat) : Fin 256 :=
  Table.encodeMeta (group raw total s d t)

variable {b : Batch} {raw : Raw}

theorem gather_eq (h : Same b raw) (s : Src) (t : Nat) (live : t < b.length s) :
    gather raw s t = b.idx (s,t) :=
  funext (h s t live)

theorem written (raw : Raw) (total : Nat) (s : Src) (t : Nat) (d : Fin 2) (r : Fin 8) :
    table raw total s (Address.field t d r) = flag d (total/16) (gather raw s t) r := by
  obtain ⟨atRow,atDomain,atReader,_⟩ := Address.field_decode t d r
  have dom : domainAt (Address.field t d r) = d := Fin.ext atDomain
  have rd : readerAt (Address.field t d r) = r := Fin.ext atReader
  rw [table,dom,rd,atRow]

theorem group_eq (h : Same b raw) (total : Nat) (s : Src) (t : Nat) (live : t < b.length s)
    (d : Fin 2) :
    group raw total s d t = Table.load (flag d (total/16) (b.idx (s,t))) := by
  unfold group
  apply congrArg Table.load
  funext r
  rw [(Address.field_route t d r).2,written,gather_eq h s t live]

theorem word_eq (h : Same b raw) (total : Nat) (s : Src) (t : Nat) (live : t < b.length s)
    (d : Fin 2) : word raw total s d t = mask d (total/16) (b.idx (s,t)) := by
  rw [word,group_eq h total s t live,Table.meta_load]

theorem presence (raw : Raw) (total : Nat) (s : Src) (d : Fin 2) (t : Nat) :
    (group raw total s d t).val ≠ 0 ↔ (word raw total s d t).val ≠ 0 := by
  unfold word Table.encodeMeta group
  rw [Table.view_load,Table.load_nonzero,Table.pack_nonzero]

theorem reduce_congr {T : Nat} {f g : Nat → Nat} (same : ∀ t, t < T → f t = g t) :
    reduced T f = reduced T g := by
  rw [reduced_range,reduced_range]
  apply congrArg List.sum
  exact List.map_congr_left (fun t ht => same t (List.mem_range.mp ht))

/-- The other three layout outputs. The rank and RDMA counters are
numbers of tokens. The expert counter is a number of positions. -/
theorem counters (h : Same b raw) (total : Nat) (s : Src) (d : Fin 2) (r : Fin 8) (e : Nat) :
    rankReduction (staged b raw) (total/16) d r s = rankRows b (total/16) d r s ∧
    domainReduction (staged b raw) (total/16) d s = domainRows b (total/16) d s ∧
    expertReduction (staged b raw) total e s = expertReduction b total e s := by
  rw [← rank_reduction b,← domain_reduction b]
  refine ⟨?_,?_,?_⟩
  · unfold rankReduction
    apply reduce_congr
    intro t ht
    simp only [staged,gather_eq h s t ht]
  · unfold domainReduction
    apply reduce_congr
    intro t ht
    simp only [staged,gather_eq h s t ht]
  · unfold expertReduction
    apply reduce_congr
    intro t ht
    simp only [staged,gather_eq h s t ht]

#print axioms same_flatten
#print axioms gather_eq
#print axioms written
#print axioms group_eq
#print axioms word_eq
#print axioms presence
#print axioms counters
end Q1.OccurrenceDelivery.LayoutSource.Flat
