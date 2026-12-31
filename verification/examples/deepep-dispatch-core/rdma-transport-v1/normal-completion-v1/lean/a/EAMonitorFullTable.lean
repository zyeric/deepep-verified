import EAMonitorFullLookup
import EAMonitorStored

/-! A table for every channel and word, including those absent from
the projected F2 test. Save finite grids eagerly at each transition.
The exact Choice and its effective candidate remain separate. -/
namespace Q1.Progress.Evening.Monitor.AllWords

abbrev Page := Word → Entries
abbrev Book := D → Page

def page (f : Page) : Page :=
  let ready := Evaluate.grid (fun d s => f (.ready d s))
  let credit := Evaluate.grid (fun d s => f (.credit d s))
  let published := Evaluate.grid (fun d s => f (.published d s))
  let nvlHead := Evaluate.grid (fun d r => f (.nvlHead d r))
  let nvlTail := Evaluate.grid (fun d r => f (.nvlTail d r))
  let retired := Evaluate.grid (fun d r => f (.retired d r))
  let reports := Evaluate.grid (fun d r => Evaluate.save (fun s => f (.report d r s)))
  fun w => match w with
    | .ready d s => ready.get d s
    | .credit d s => credit.get d s
    | .published d s => published.get d s
    | .nvlHead d r => nvlHead.get d r
    | .nvlTail d r => nvlTail.get d r
    | .retired d r => retired.get d r
    | .report d r s => (reports.get d r).get s

def store (b : Book) : Book := (Evaluate.save (fun c => page (b c))).get

theorem page_eq (f : Page) : page f = f := by
  funext w
  cases w <;> simp [page]

theorem store_eq (b : Book) : store b = b := by
  simp [store,page_eq]

structure Ledger (l : Launch) where
  current : Machine l
  elapsed : Nat
  book : Book

variable {l : Launch} {v : Pair.Trace l}

def level (x : Machine l) (c : D) (w : Word) :=
  w.value ((channel x c).state.cut (l.slice c))

def beginAt (l : Launch) : Ledger l :=
  let x := start l
  ⟨x,0,store fun c w => [(level x c w,0)]⟩

def enter (x : Ledger l) (k : Choice) : Ledger l :=
  let y := consume x.current k
  ⟨y,x.elapsed+1,store fun c w =>
    insert (x.book c w) (level x.current c w) (level y c w) (x.elapsed+1)⟩

def atCut (v : Pair.Trace l) (i : Nat) : Ledger l :=
  ⟨bindAt v i,i,fun c w => record (v.channel c) i w⟩

theorem world (v : Pair.Trace l) (i c) :
    (channel (bindAt v i) c).state = (v.channel c).state i := by
  rcases two c with rfl | rfl <;> rfl

theorem level_eq (v : Pair.Trace l) (i c w) :
    level (bindAt v i) c w = w.value ((v.channel c).cut i) :=
  congrArg (fun z : World => w.value (z.cut (l.slice c))) (world v i c)

theorem initial_ledger (init : v.state 0 = Pair.initial l) :
    beginAt l = atCut v 0 := by
  simp only [beginAt,atCut,initial init,store_eq,level_eq,record,history]

theorem next_ledger (v : Pair.Trace l) (i : Nat) :
    enter (atCut v i) (v.offer i) = atCut v (i+1) := by
  simp only [enter,atCut,consume_eq,next,store_eq,level_eq,record,history]

/-- Retrieve the first cut carrying the actual sampled value. Calling
lookup for an unrequested word does not establish that any read happened. -/
def lookup (x : Ledger l) (k : Choice) (c : D) (w : Word) (lane : L) : Option Nat :=
  (x.book c w).lookup ((channel x.current c).state.values (l.slice c) (k.atChannel c) w lane)

theorem lookup_iff (v : Pair.Trace l) (i c w lane j) :
    lookup (atCut v i) (v.offer i) c w lane = some j ↔
      Birth (v.channel c) i w lane j := by
  simp only [lookup,atCut,world]
  exact query_iff (v.channel c) i w lane j

theorem present_iff (v : Pair.Trace l) (i c w lane) :
    (lookup (atCut v i) (v.offer i) c w lane).isSome = true ↔
      Origin (v.channel c) i w lane := by
  simp only [lookup,atCut,world]
  exact exists_iff (v.channel c) i w lane

theorem per_word (v : Pair.Trace l) (i c w) :
    ((atCut v i).book c w).length + w.value ((v.channel c).cut 0) ≤
      w.value ((v.channel c).cut i) + 1 :=
  size (f := fun t => w.value ((v.channel c).cut t))
    (fun _ _ le => Evening.monotone (v.channel c) w le) i

#assert_proof_axioms page_eq
#assert_proof_axioms store_eq
#assert_proof_axioms world
#assert_proof_axioms level_eq
#assert_proof_axioms initial_ledger
#assert_proof_axioms next_ledger
#assert_proof_axioms lookup_iff
#assert_proof_axioms present_iff
#assert_proof_axioms per_word
end Q1.Progress.Evening.Monitor.AllWords
