import EAMonitorFull

/-! Materialize pages behind records before returning a function-valued
field. The executable specialization is equal to the original fold. -/
namespace Q1.Progress.Evening.Monitor.AllWords

structure FrozenPage where
  get : Page

@[noinline] def cache (f : Page) : FrozenPage :=
  let ready := Evaluate.grid (fun d s => f (.ready d s))
  let credit := Evaluate.grid (fun d s => f (.credit d s))
  let published := Evaluate.grid (fun d s => f (.published d s))
  let nvlHead := Evaluate.grid (fun d r => f (.nvlHead d r))
  let nvlTail := Evaluate.grid (fun d r => f (.nvlTail d r))
  let retired := Evaluate.grid (fun d r => f (.retired d r))
  let reports := Evaluate.grid (fun d r => Evaluate.save (fun s => f (.report d r s)))
  ⟨fun w => match w with
    | .ready d s => ready.get d s
    | .credit d s => credit.get d s
    | .published d s => published.get d s
    | .nvlHead d r => nvlHead.get d r
    | .nvlTail d r => nvlTail.get d r
    | .retired d r => retired.get d r
    | .report d r s => (reports.get d r).get s⟩

theorem cache_eq (f : Page) : (cache f).get = f := by
  funext w
  cases w <;> simp [cache]

variable {l : Launch}

def fastAll {n : Nat} (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

theorem fastAll_iff {n : Nat} (f : Fin n → Bool) :
    fastAll f = true ↔ ∀ j, f j = true := by
  rw [fastAll,List.all_eq_true]
  exact ⟨fun h j => h j (List.mem_finRange j),fun h j _ => h j⟩

def fastEndpoints (x : Ledger l) (k : Choice) :=
  fastAll (fun c => fastAll (covered x k c))

theorem fastCells (x : Ledger l) (k : Choice) :
    fastEndpoints x k = true ↔ ∀ c lane, covered x k c lane = true :=
  (fastAll_iff (fun c => fastAll (covered x k c))).trans
    (forall_congr' fun c => fastAll_iff (covered x k c))

theorem fastEndpoints_eq (x : Ledger l) (k : Choice) :
    fastEndpoints x k = endpoints x k :=
  Bool.eq_iff_iff.mpr ((fastCells x k).trans (endpoint_cells x k).symm)

def cachedEnter (x : Ledger l) (k : Choice) : Ledger l :=
  let y := consume x.current k
  let b := Evaluate.save fun c : D => (cache fun w =>
    insert (x.book c w) (level x.current c w) (level y c w) (x.elapsed+1)).get
  ⟨y,x.elapsed+1,b.get⟩

theorem cachedEnter_eq (x : Ledger l) (k : Choice) : cachedEnter x k = enter x k := by
  simp only [cachedEnter,enter,Evaluate.save_eq,cache_eq,store_eq]

def cachedStep (x : Cursor l) (k : Choice) : Cursor l :=
  let old := x.ledger
  let y := cachedEnter old k
  let h := fastEndpoints old k
  ⟨y,mark x.noOrigin old.elapsed h,
    mark x.rejected old.elapsed (selected old.current k),
    mark x.strict old.elapsed (h && consistent old y k)⟩

theorem cachedStep_eq : @cachedStep l = @step l := by
  funext x k
  simp only [cachedStep,step,cachedEnter_eq,fastEndpoints_eq]

def checkpoint (v : Pair.Trace l) (n : Nat) :=
  (Native.tape v.offer n).foldl cachedStep (initialCursor l)

theorem checkpoint_eq (v : Pair.Trace l) (n : Nat) :
    checkpoint v n = atTime v n := by
  rw [checkpoint,cachedStep_eq,atTime,run]

#assert_proof_axioms fastAll_iff
#assert_proof_axioms fastCells
#assert_proof_axioms fastEndpoints_eq
#assert_proof_axioms cache_eq
#assert_proof_axioms cachedEnter_eq
#assert_proof_axioms cachedStep_eq
#assert_proof_axioms checkpoint_eq
end Q1.Progress.Evening.Monitor.AllWords
