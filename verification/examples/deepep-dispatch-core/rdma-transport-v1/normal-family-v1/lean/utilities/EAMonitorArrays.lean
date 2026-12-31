import EAMonitorEager

/-! A storage variant with only materialized vector fields in the book.
No delayed Word → Entries or channel → page closure crosses a tick.
It refines the same fold on arbitrary lists, even after rejection. -/
namespace Q1.Progress.Evening.Monitor.AllWords.Dense

abbrev Grid (n : Nat) := Vector (Vector Entries n) 2

structure Image where
  ready : Grid 2
  credit : Grid 2
  published : Grid 2
  nvlHead : Grid 8
  nvlTail : Grid 8
  retired : Grid 8
  reports : Vector (Vector (Vector Entries 2) 8) 2

@[noinline] def snapshot (f : Page) : Image where
  ready := Vector.ofFn fun d => Vector.ofFn fun s => f (.ready d s)
  credit := Vector.ofFn fun d => Vector.ofFn fun s => f (.credit d s)
  published := Vector.ofFn fun d => Vector.ofFn fun s => f (.published d s)
  nvlHead := Vector.ofFn fun d => Vector.ofFn fun r => f (.nvlHead d r)
  nvlTail := Vector.ofFn fun d => Vector.ofFn fun r => f (.nvlTail d r)
  retired := Vector.ofFn fun d => Vector.ofFn fun r => f (.retired d r)
  reports := Vector.ofFn fun d => Vector.ofFn fun r => Vector.ofFn fun s => f (.report d r s)

def Image.page (x : Image) : Page
  | .ready d s => x.ready[d.val][s.val]
  | .credit d s => x.credit[d.val][s.val]
  | .published d s => x.published[d.val][s.val]
  | .nvlHead d r => x.nvlHead[d.val][r.val]
  | .nvlTail d r => x.nvlTail[d.val][r.val]
  | .retired d r => x.retired[d.val][r.val]
  | .report d r s => x.reports[d.val][r.val][s.val]

theorem page_eq (f : Page) : (snapshot f).page = f := by
  funext w
  cases w <;> simp [Image.page,snapshot]

abbrev Images := Vector Image 2

@[noinline] def pack (g : Book) : Images :=
  Vector.ofFn fun c => snapshot (g c)

def unpack (z : Images) : Book := fun c => z[c.val].page

theorem unpack_pack (g : Book) : unpack (pack g) = g := by
  funext c
  simp [unpack,pack,page_eq]

structure State (l : Launch) where
  machine : Machine l
  elapsed : Nat
  image : Images
  noOrigin : Option Nat
  rejected : Option Nat
  strict : Option Nat

variable {l : Launch}

def State.toCursor (x : State l) : Cursor l :=
  ⟨⟨x.machine,x.elapsed,unpack x.image⟩,x.noOrigin,x.rejected,x.strict⟩

def initial (l : Launch) : State l :=
  let x := start l
  ⟨x,0,pack fun c w => [(level x c w,0)],none,none,none⟩

def update (x : State l) (k : Choice) : State l :=
  let old := x.toCursor.ledger
  let y := consume x.machine k
  let n := x.elapsed+1
  let z := pack fun c w =>
    insert (old.book c w) (level x.machine c w) (level y c w) n
  let h := fastEndpoints old k
  ⟨y,n,z,mark x.noOrigin x.elapsed h,
    mark x.rejected x.elapsed (selected x.machine k),
    mark x.strict x.elapsed (h && consistent old ⟨y,n,unpack z⟩ k)⟩

theorem initial_eq (l : Launch) : (initial l).toCursor = initialCursor l := by
  simp only [initial,State.toCursor,unpack_pack,initialCursor,beginAt,store_eq]

theorem update_eq (x : State l) (k : Choice) :
    (update x k).toCursor = step x.toCursor k := by
  simp only [update,State.toCursor,unpack_pack,fastEndpoints_eq,step,enter,store_eq]

theorem fold_eq (x : State l) (p : List Choice) :
    (p.foldl update x).toCursor = p.foldl step x.toCursor := by
  induction p generalizing x with
  | nil => rfl
  | cons k p ih => rw [List.foldl_cons,List.foldl_cons,ih,update_eq]

def evaluate (l : Launch) (p : List Choice) := (p.foldl update (initial l)).toCursor

theorem evaluate_eq (l : Launch) (p : List Choice) : evaluate l p = run l p := by
  rw [evaluate,fold_eq,initial_eq,run]

#assert_proof_axioms page_eq
#assert_proof_axioms unpack_pack
#assert_proof_axioms initial_eq
#assert_proof_axioms update_eq
#assert_proof_axioms fold_eq
#assert_proof_axioms evaluate_eq
end Q1.Progress.Evening.Monitor.AllWords.Dense
