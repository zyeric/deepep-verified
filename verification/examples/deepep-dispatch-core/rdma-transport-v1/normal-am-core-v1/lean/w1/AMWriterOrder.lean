import AMObserved

/-! A coherence extension with two classes. All writes in a downward
closed set come first, preserving the schedule order inside each class.
Every read can choose the last write in this new order among its old
chronological predecessors. No finite event carrier is needed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.WriterOrder
open EveningC.SerialCut (program prior)
open _root_.W2.Open (Intervals)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {L : E → Prop} {r i j k : E}

def placed (s : EveningC.SerialCut.Schedule E A) (L : E → Prop) (i j : E) :=
  (L i ∧ ¬ L j) ∨ ((L i ↔ L j) ∧ prior s i j)

def order (s : EveningC.SerialCut.Schedule E A) (L : E → Prop) (i j : E) :=
  s.access i = .write ∧ s.access j = .write ∧ s.addr i = s.addr j ∧ placed s L i j

def eligible (s : EveningC.SerialCut.Schedule E A) (r i : E) :=
  s.access i = .write ∧ s.addr i = s.addr r ∧ prior s i r

def last (s : EveningC.SerialCut.Schedule E A) (L : E → Prop) (r i : E) :=
  eligible s r i ∧ ∀ j, eligible s r j → ¬ order s L i j

theorem placedTrans (x : placed s L i j) (y : placed s L j k) : placed s L i k := by
  rcases x with ⟨left,out⟩ | ⟨eq,before⟩ <;>
    rcases y with ⟨mid,away⟩ | ⟨same,after⟩
  · exact .inl ⟨left,away⟩
  · exact .inl ⟨left,fun a => out (same.mpr a)⟩
  · exact .inl ⟨eq.mpr mid,away⟩
  exact .inr ⟨eq.trans same,EveningC.SerialCut.trans before after⟩

theorem consistentDir (time : prior s i j) (past : L j → L i) : placed s L i j := by
  by_cases hit : L i → L j
  · exact .inr ⟨⟨hit,past⟩,time⟩
  have left : L i := Classical.byContradiction (fun no => hit (fun yes => (no yes).elim))
  exact .inl ⟨left,fun right => hit (fun _ => right)⟩

theorem comparable (time : prior s i j ∨ prior s j i) :
    placed s L i j ∨ placed s L j i := by
  by_cases same : L i ↔ L j
  · exact time.elim (fun h => .inl (.inr ⟨same,h⟩)) (fun h => .inr (.inr ⟨same.symm,h⟩))
  by_cases left : L i
  · exact .inl (.inl ⟨left,fun b => same ⟨fun _ => b,fun _ => left⟩⟩)
  have right : L j := Classical.byContradiction
    (fun no => same ⟨fun a => (left a).elim,fun b => (no b).elim⟩)
  exact .inr (.inl ⟨right,left⟩)

theorem trans (x : order s L i j) (y : order s L j k) : order s L i k :=
  ⟨x.1,y.2.1,x.2.2.1.trans y.2.2.1,placedTrans x.2.2.2 y.2.2.2⟩

theorem irrefl (s : EveningC.SerialCut.Schedule E A) (L : E → Prop) (i : E) :
    ¬ order s L i i := by
  intro h
  rcases h.2.2.2 with ⟨on0,off⟩ | ⟨_,time⟩
  · exact off on0
  exact EveningC.SerialCut.irrefl _ time

theorem total (span : Intervals s) (L : E → Prop)
    (wi : s.access i = .write) (wj : s.access j = .write)
    (eq : s.addr i = s.addr j) (ne : i ≠ j) : order s L i j ∨ order s L j i :=
  (comparable (L := L) (span.ordered i j wi wj eq ne)).elim
    (fun h => .inl ⟨wi,wj,eq,h⟩) (fun h => .inr ⟨wj,wi,eq.symm,h⟩)

theorem bounded (S : E → Prop) (gen : E → Nat) (hit : ∃ z, S z) (n : Nat)
    (limit : ∀ z, S z → gen z < n) :
    ∃ z, S z ∧ ∀ q, S q → gen q ≤ gen z := by
  induction n with
  | zero =>
    obtain ⟨z,h⟩ := hit
    exact (Nat.not_lt_zero _ (limit z h)).elim
  | succ n ih =>
    by_cases found : ∃ z, S z ∧ gen z = n
    · obtain ⟨z,h,eq⟩ := found
      refine ⟨z,h,?_⟩
      intro q yes
      rw [eq]
      exact Nat.le_of_lt_succ (limit q yes)
    apply ih
    intro z h
    have le := limit z h
    have ne : gen z ≠ n := fun eq => found ⟨z,h,eq⟩
    omega

theorem existsLast (span : Intervals s) (rank : Ranked (program s))
    (L : E → Prop) (r : E) (rd : s.access r = .read) : ∃ i, last s L r i := by
  obtain ⟨gen,increases,bound⟩ := rank
  obtain ⟨n,cap⟩ := bound r rd
  have limit : ∀ i, eligible s r i → gen i < n :=
    fun i h => cap i h.1 h.2.1 h.2.2
  have inc : ∀ a b, order s L a b → prior s a b → gen a < gen b :=
    fun a b h time => increases a b h.1 h.2.1 h.2.2.1 time
  by_cases outside : ∃ z, eligible s r z ∧ ¬ L z
  · obtain ⟨i,⟨hit,off⟩,maximal⟩ :=
      bounded (fun z => eligible s r z ∧ ¬ L z) gen outside n (fun q h => limit q h.1)
    refine ⟨i,hit,?_⟩
    intro j ready later
    rcases later.2.2.2 with ⟨on0,_⟩ | ⟨same,before⟩
    · exact off on0
    exact Nat.not_lt_of_ge (maximal j ⟨ready,fun h => off (same.mpr h)⟩) (inc i j later before)
  have source := span.spans r rd
  have hit : ∃ z, eligible s r z :=
    ⟨s.fromWrite r,source.writer,source.alias,source.supply⟩
  obtain ⟨i,ok,maximal⟩ := bounded (eligible s r) gen hit n limit
  refine ⟨i,ok,?_⟩
  intro j ready later
  rcases later.2.2.2 with ⟨_,off⟩ | ⟨_,before⟩
  · exact outside ⟨j,ready,off⟩
  exact Nat.not_lt_of_ge (maximal j ready) (inc i j later before)

#assert_proof_axioms placedTrans
#assert_proof_axioms consistentDir
#assert_proof_axioms comparable
#assert_proof_axioms trans
#assert_proof_axioms irrefl
#assert_proof_axioms total
#assert_proof_axioms bounded
#assert_proof_axioms existsLast
#print axioms existsLast
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.WriterOrder
