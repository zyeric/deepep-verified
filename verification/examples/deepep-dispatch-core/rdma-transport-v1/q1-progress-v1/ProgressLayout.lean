import ProgressClients

namespace Q1.Progress
open N9.ForwarderBatch (RecordImage PrefixWords ReportAddress decodePrefix)

namespace Launch
variable (a : Launch)

/-- get_channel_task_range for two channels in mathematical arithmetic.
Other cuts used in the theorems need not be selected by the host. -/
def source : Launch := {a with cut := fun s => (a.length s + 1) / 2,nvlLag := 0}

theorem source_range (s c) :
    let size := (a.length s + 1) / 2
    let first := min (size * c.val) (a.length s)
    let last := min (first + size) (a.length s)
    (a.source.slice c).first s = first ∧ (a.source.slice c).count s = last - first := by
  rcases two c with rfl | rfl <;> simp [source,slice,split] <;> omega

def packets (d : D) (s : S) : List RecordImage :=
  ((List.range (a.length s)).filter (fun i => (a.mask s d i).val != 0)).map
    (fun i => ⟨s,i,(a.mask s d i).val⟩)

/-- Channel-local filtering and the original global stream agree as
ordered records, including masks and global token identities. -/
theorem append_records (d s) :
    (a.slice 0).records d s ++ (a.slice 1).records d s = a.packets d s := by
  have splitRange : List.range (a.length s) = List.range (a.split s) ++
      (List.range (a.length s - a.split s)).map (fun i => a.split s + i) := by
    rw [← List.range_add, Nat.add_sub_of_le (show a.split s ≤ a.length s from Nat.min_le_right _ _)]
  simp [packets,splitRange,List.filter_append,List.filter_map,List.map_append,List.map_map,
    Function.comp_def,Input.records,Input.tokens,Input.flags,slice]

theorem total (d s) :
    (a.slice 0).total d s + (a.slice 1).total d s = (a.packets d s).length := by
  rw [← a.append_records]
  simp [Input.records,Input.total]

theorem readerCount (d r s) :
    (a.slice 0).rowCount d r s + (a.slice 1).rowCount d r s =
      ((a.packets d s).filter (fun p => p.mask.testBit r.val)).length := by
  rw [← a.append_records]
  simp [List.filter_append,Input.records,List.filter_map,Function.comp_def,Input.rowCount]

/-- Unrebased metadata. Starts are the preceding channel's realized sizes,
not synthetic tape positions. Model cfg drops these common offsets. -/
def words (c d : D) (r : R) (s : S) : PrefixWords :=
  let lo := if c = 0 then 0 else (a.slice 0).total d s
  let row := if c = 0 then 0 else (a.slice 0).rowCount d r s
  ⟨Input.encode row,Input.encode (row + (a.slice c).rowCount d r s),
    Input.encode lo,Input.encode (lo + (a.slice c).total d s)⟩

theorem adjacent (d r s) :
    (a.words 0 d r s).rdmaStart = -1 ∧
    (a.words 0 d r s).rdmaEnd = (a.words 1 d r s).rdmaStart ∧
    (a.words 0 d r s).nvlStart = -1 ∧
    (a.words 0 d r s).nvlEnd = (a.words 1 d r s).nvlStart ∧
    decodePrefix (a.words 1 d r s).rdmaEnd = (a.packets d s).length ∧
    decodePrefix (a.words 1 d r s).nvlEnd =
      ((a.packets d s).filter (fun p => p.mask.testBit r.val)).length := by
  rw [← a.total,← a.readerCount]
  simp [words,Input.encode,decodePrefix] <;> omega

theorem rebase (c d r s) :
    let v := a.words c d r s
    let w := ((a.slice c).cfg d r).metadata s
    v.ready ∧ v.remaining = w.remaining ∧ v.remaining = (a.slice c).total d s ∧
      decodePrefix v.nvlEnd - decodePrefix v.nvlStart =
        decodePrefix w.nvlEnd - decodePrefix w.nvlStart ∧
      decodePrefix v.nvlEnd - decodePrefix v.nvlStart = (a.slice c).rowCount d r s := by
  simp [words,Input.cfg,PrefixWords.ready,PrefixWords.remaining,Input.encode,decodePrefix] <;> omega

end Launch

namespace Layout

def reader (c : D) (warp : R) : R := Fin.ofNat 8 (warp.val + c.val)
def forwarder (c : D) (r : R) : R := Fin.ofNat 8 (r.val + 8 - c.val)
def receiver (c : D) (warp : R) : R := Fin.ofNat 8 (8 + warp.val + c.val - 7)

/-- Even forwarder and odd receiver blocks. Receiver warps 8..15
start after seven sender warps and one sender coordinator. -/
theorem rotation (c : D) (w : R) :
    reader c (forwarder c w) = w ∧ forwarder c (reader c w) = w ∧
    receiver c (Fin.ofNat 8 (w.val + 7 - c.val)) = w ∧
    (2 * c.val) % 2 = 0 ∧ (2 * c.val + 1) / 2 = c.val := by decide +revert +kernel

/-- Lift a normalized row to a logical block address. No claim about
byte offsets, physical memory aliasing, or inter-invocation reuse. -/
def address (a : Launch) (c d : D) (w : R) (s : S) : ReportAddress :=
  { ((a.slice c).cfg d (reader c w)).owner.report s with block := 2 * c.val }

theorem unique (a : Launch) (c d w s b e v t) :
    address a c d w s = address a b e v t ↔ c = b ∧ d = e ∧ w = v ∧ s = t := by
  constructor
  · intro h
    have block : 2 * c.val = 2 * b.val := congrArg ReportAddress.block h
    have rank : d.val * 8 = e.val * 8 := congrArg (fun p => p.rank.val) h
    have same : c = b := Fin.ext (by omega)
    subst b
    have row : reader c w = reader c v := by
      simpa [address,N9.ForwarderBatch.Owner.report] using congrArg ReportAddress.row h
    exact ⟨rfl,Fin.ext (by omega), (rotation c w).2.1.symm.trans
      ((congrArg (forwarder c) row).trans (rotation c v).2.1),congrArg ReportAddress.column h⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

/-- Fixed source NVL index zero. The forwarder chooses destination
peer r on rank 8*d. Its receiver is on rank 8*d+r and chooses *source*
peer zero. These two target-rank fields need not agree. -/
structure Actor where
  rank : Nat
  block : Nat
  warp : Nat
  deriving DecidableEq

def rxIndex (c : D) : R := Fin.ofNat 8 (7 - c.val)

def producer (c d : D) (r : R) : Actor :=
  ⟨8*d.val,2*c.val,(forwarder c r).val⟩

def consumer (c d : D) (r : R) : Actor :=
  ⟨8*d.val+r.val,2*c.val+1,8+(rxIndex c).val⟩

theorem endpoints (c d : D) (r : R) :
    reader c (forwarder c r) = r ∧ receiver c (rxIndex c) = 0 ∧
    (consumer c d r).rank / 8 = d.val ∧ (consumer c d r).rank % 8 = r.val ∧
    (producer c d r).rank = (consumer c d r).rank - r.val ∧
    (producer c d r).block / 2 = c.val ∧ (consumer c d r).block / 2 = c.val ∧
    (producer c d r).warp < 8 ∧ 8 ≤ (consumer c d r).warp ∧ (consumer c d r).warp < 16 :=
  by decide +revert +kernel

theorem distinct (c d b e : D) (r q : R) :
    (producer c d r = producer b e q ↔ c = b ∧ d = e ∧ r = q) ∧
    (consumer c d r = consumer b e q ↔ c = b ∧ d = e ∧ r = q) ∧
    producer c d r ≠ consumer b e q := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro eq
    have block := congrArg Actor.block eq
    have rank := congrArg Actor.rank eq
    have warp := congrArg Actor.warp eq
    simp only [producer] at block rank warp
    have same : c = b := Fin.ext (by omega)
    subst b
    exact ⟨rfl,Fin.ext (by omega), (rotation c r).1.symm.trans
      ((congrArg (reader c) (Fin.ext warp)).trans (rotation c q).1)⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl
  · intro eq
    have block := congrArg Actor.block eq
    have rank := congrArg Actor.rank eq
    simp only [consumer] at block rank
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl
  · intro eq
    have block := congrArg Actor.block eq
    simp only [producer,consumer] at block
    omega

end Layout

theorem Cases.hostSplit :
    (uneven.source.slice 0).count 0 = 6 ∧ (uneven.source.slice 1).count 1 = 3 ∧
    (uneven.source.slice 0).total 0 0 = 5 ∧ (uneven.source.slice 1).total 0 0 = 6 ∧
    Pair.Witness uneven.source := by
  exact ⟨rfl,rfl,rfl,rfl,Pair.witnesses _⟩

#assert_proof_axioms Launch.source_range
#assert_proof_axioms Launch.append_records
#assert_proof_axioms Launch.adjacent
#assert_proof_axioms Launch.rebase
#assert_proof_axioms Layout.unique
#assert_proof_axioms Layout.endpoints
#assert_proof_axioms Layout.distinct
#assert_proof_axioms Cases.hostSplit
end Q1.Progress
