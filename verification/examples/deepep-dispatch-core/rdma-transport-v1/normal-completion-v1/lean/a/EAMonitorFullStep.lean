import EAMonitorFullTable
import EABacked

/-! Per-lane checks for every word actually requested. The optional
outer result distinguishes no request from a missing historical value.
The FullStep test checks the last flag directly, even after prior loss. -/
namespace Q1.Progress.Evening.Monitor.AllWords
open CreditBridge CreditBridge.Lift Viability
variable {l : Launch} {v : Pair.Trace l} {c : D} {w : Word} {lane : L} {i : Nat}

def request (x : Ledger l) (k : Choice) (c : D) (lane : L) : Option Word :=
  (channel x.current c).state.asks (l.slice c) lane (k.atChannel c).site

def inspect (x : Ledger l) (k : Choice) (c : D) (lane : L) : Option (Word × Nat × Option Nat) :=
  (request x k c lane).map fun w =>
    (w,(channel x.current c).state.values (l.slice c) (k.atChannel c) w lane,lookup x k c w lane)

def covered (x : Ledger l) (k : Choice) (c : D) (lane : L) : Bool :=
  match request x k c lane with
  | none => true
  | some w => (lookup x k c w lane).isSome

def allFin {n : Nat} (f : Fin n → Bool) : Bool :=
  decide (∀ j, f j = true)

theorem allFin_iff {n : Nat} (f : Fin n → Bool) :
    allFin f = true ↔ ∀ j, f j = true :=
  decide_eq_true_iff (p := ∀ j, f j = true)

def endpoints (x : Ledger l) (k : Choice) :=
  allFin (fun c => allFin (covered x k c))

theorem endpoint_cells (x : Ledger l) (k : Choice) :
    endpoints x k = true ↔ ∀ c lane, covered x k c lane = true :=
  (allFin_iff (fun c => allFin (covered x k c))).trans
    (forall_congr' fun c => allFin_iff (covered x k c))

def consistent (x y : Ledger l) (k : Choice) :=
  decide (∀ c d, ¬ LastSplit d (k.atChannel c).site
    ((channel x.current c).state.scan d) ((channel y.current c).state.scan d))

theorem request_eq (v : Pair.Trace l) (i c lane) :
    request (atCut v i) (v.offer i) c lane =
      ((v.channel c).state i).asks (l.slice c) lane ((v.channel c).site i) := by
  change ((channel (bindAt v i) c).state).asks _ _ ((v.channel c).site i) = _
  rw [world]

theorem actual (ask : AtRead (v.channel c) i w lane) :
    inspect (atCut v i) (v.offer i) c lane =
      some (w,(v.channel c).values i w lane,lookup (atCut v i) (v.offer i) c w lane) := by
  unfold AtRead at ask
  rw [inspect,request_eq,ask,Option.map_some]
  change some (w,(channel (bindAt v i) c).state.values (l.slice c) ((v.channel c).offer i) w lane,
    lookup (atCut v i) (v.offer i) c w lane) = _
  rw [world,Run.values]

theorem birth_iff (ask : AtRead (v.channel c) i w lane) (j : Nat) :
    inspect (atCut v i) (v.offer i) c lane =
      some (w,(v.channel c).values i w lane,some j) ↔ Birth (v.channel c) i w lane j := by
  rw [actual (v := v) (c := c) ask,←lookup_iff v i c w lane j]
  exact ⟨fun h => congrArg (fun z : Word × Nat × Option Nat => z.2.2) (Option.some.inj h),
    fun e => by rw [e]⟩

theorem covered_iff (v : Pair.Trace l) (i c lane) :
    covered (atCut v i) (v.offer i) c lane = true ↔
      ∀ w, AtRead (v.channel c) i w lane → Origin (v.channel c) i w lane := by
  rw [covered,request_eq]
  unfold AtRead
  cases req : ((v.channel c).state i).asks (l.slice c) lane ((v.channel c).site i) with
  | none => simp
  | some w =>
    change (lookup (atCut v i) (v.offer i) c w lane).isSome = true ↔ _
    rw [present_iff]
    constructor
    · intro ok other eq
      obtain rfl := Option.some.inj eq
      exact ok
    exact fun h => h w rfl

theorem endpoints_iff (v : Pair.Trace l) (i : Nat) :
    endpoints (atCut v i) (v.offer i) = true ↔ ∀ c, Historical (v.channel c) i := by
  refine (endpoint_cells (atCut v i) (v.offer i)).trans ?_
  apply forall_congr'
  intro c
  constructor
  · intro ok w lane req
    exact (covered_iff v i c lane).mp (ok lane) w req
  intro ok lane
  exact (covered_iff v i c lane).mpr (fun w req => ok w lane req)

theorem missing (bad : endpoints (atCut v i) (v.offer i) = false) :
    ∃ c w lane, AtRead (v.channel c) i w lane ∧
      inspect (atCut v i) (v.offer i) c lane =
        some (w,(v.channel c).values i w lane,none) := by
  apply Classical.byContradiction
  intro absent
  have yes : endpoints (atCut v i) (v.offer i) = true := by
    apply (endpoints_iff v i).mpr
    intro c w lane ask
    apply (present_iff v i c w lane).mp
    cases eq : lookup (atCut v i) (v.offer i) c w lane with
    | none => exact False.elim (absent ⟨c,w,lane,ask,by rw [actual (v := v) (c := c) (w := w) (lane := lane) (i := i) ask,eq]⟩)
    | some j => rfl
  exact Bool.false_ne_true (bad.symm.trans yes)

theorem consistent_iff (v : Pair.Trace l) (i : Nat) :
    consistent (atCut v i) (atCut v (i+1)) (v.offer i) = true ↔
    ∀ c d, ¬ SplitAtLast (v.channel c) d i := by
  rw [consistent,decide_eq_true_eq]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro d
  change ¬ LastSplit d ((v.channel c).site i) ((channel (bindAt v i) c).state.scan d)
    ((channel (bindAt v (i+1)) c).state.scan d) ↔ _
  rw [world,world]
  unfold LastSplit SplitAtLast board
  rw [aligned_iff]

theorem strict_iff (v : Pair.Trace l) (i : Nat) :
    (endpoints (atCut v i) (v.offer i) &&
      consistent (atCut v i) (atCut v (i+1)) (v.offer i)) = true ↔ FullStep v i := by
  rw [Bool.and_eq_true,endpoints_iff,consistent_iff]
  exact ⟨fun h c => ⟨h.1 c,h.2 c⟩,fun h => ⟨fun c => (h c).1,fun c => (h c).2⟩⟩

#assert_proof_axioms allFin_iff
#assert_proof_axioms endpoint_cells
#assert_proof_axioms request_eq
#assert_proof_axioms actual
#assert_proof_axioms birth_iff
#assert_proof_axioms covered_iff
#assert_proof_axioms endpoints_iff
#assert_proof_axioms missing
#assert_proof_axioms consistent_iff
#assert_proof_axioms strict_iff
end Q1.Progress.Evening.Monitor.AllWords
