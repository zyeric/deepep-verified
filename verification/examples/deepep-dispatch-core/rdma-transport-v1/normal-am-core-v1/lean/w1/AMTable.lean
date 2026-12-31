import AMOrder
import NWRun

/-! No PO is needed for this observation alone. The stream already assigns
the value to each emit, even when dependencies on earlier data are absent.
Do not infer that an unordered execution computes these writes from its reads. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution Program)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream
open EveningC.SerialCut (program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {X : Execution (Event p) Nat} {k : Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

theorem uniqueEmit (e : Ended v) (f : F) (w : Event p)
    (wr : (program sch).access w = .write)
    (same : (program sch).address w = (program sch).address (fetch p e f)) :
    w = emit p e f := by
  rcases w with a | b | c | d | (⟨q,g⟩ | r)
  · cases same
  · cases same
  · cases same
  · cases same
  · have eq : (q.dest,g) = (e.dest,f) :=
      Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj same)))
    have uq := q.dense e (Prod.mk.inj eq).1
    have uf := (Prod.mk.inj eq).2
    subst q g
    rfl
  cases wr

/-- The observation only needs the read, its actual writer's location
and value, and the absence of extra output writers. -/
theorem fetchFixed {P : Program (Event p) Place Nat} (ok : Consistent P X)
    (loc : P.address = (program sch).address)
    (stores : P.writeValue = (program sch).writeValue)
    (subset : ∀ w, P.access w = .write → (program sch).access w = .write)
    (e : Ended v) (f : F) (read : P.access (fetch p e f) = .read) :
    X.readsFrom (fetch p e f) = emit p e f ∧
    X.readValue (fetch p e f) = e.result u.bytes f := by
  have same := ok.rfSameAddress read
  rw [loc] at same
  have src := uniqueEmit u cold p e f _ (subset _ (ok.rfIsWrite read)) same
  have value := ok.valueAgreement read
  rw [stores,src] at value
  exact ⟨src,value⟩

theorem cellEq {Y : Execution (Event p) Nat}
    (same : ∀ (e : Ended v) (f : F), e.last < k →
      X.readValue (fetch p e f) = Y.readValue (fetch p e f)) :
    Cell X k = Cell Y k := by
  funext d r s t j f a
  apply propext
  constructor
  · rintro ⟨e,l,b,c,o,m,h⟩
    exact ⟨e,l,b,c,o,m,(same e f l).symm.trans h⟩
  rintro ⟨e,l,b,c,o,m,h⟩
  exact ⟨e,l,b,c,o,m,(same e f l).trans h⟩

theorem cutEq {P : Program (Event p) Place Nat} (ok : Consistent P X)
    (loc : P.address = (program sch).address)
    (stores : P.writeValue = (program sch).writeValue)
    (subset : ∀ w, P.access w = .write → (program sch).access w = .write)
    (live : ∀ (e : Ended v) (f : F), e.last < k → P.access (fetch p e f) = .read) :
    Cell X k = Cell (execution sch) k := by
  apply cellEq
  exact fun e f l => (fetchFixed u cold p ok loc stores subset e f (live e f l)).2

variable {p}
theorem unorderedFinite {R : Event p → Event p → Prop}
    (ok : Consistent (ordered (prefixAt u.bytes cold p k) R) X) :
    Cell X k = Cell (execution sch) k ∧ Exact (v := v) u k (Cell X k) := by
  have eq := cutEq u cold p ok rfl rfl (k := k)
    (fun _ wr => (_root_.W2.Mask.wr.mp wr).2)
    (fun e f l => (receiver u.bytes cold p e (.x 0) 0 f).2.2.2.2.mpr l)
  refine ⟨eq,?_⟩
  rw [eq]
  exact ((allRuns u cold).2 p).2.1.outputs k

/-- The logical public table has no program-order premise. This theorem
does not make ANY consistency claim for the restricted execution. -/
theorem unordered {R : Event p → Event p → Prop}
    (ok : Consistent (ordered (program sch) R) X) :
    Cell X = Cell (execution sch) := by
  funext n
  exact cutEq u cold p ok rfl rfl (fun _ h => h) (fun _ _ _ => rfl)

theorem unorderedActive {R : Event p → Event p → Prop}
    (ok : Consistent (ordered (maskP (program sch) (active sch)) R) X) :
    Cell X = Cell (execution sch) := by
  funext n
  exact cutEq u cold p ok rfl rfl (fun _ wr => (_root_.W2.Mask.wr.mp wr).2)
    (fun e f _ => _root_.W2.Mask.rd.mpr ⟨by change CommVerify.EventGraph.Access.read ≠ .other; decide,rfl⟩)

structure Tables (X : Execution (Event p) Nat) : Prop where
  outputs : ∀ k, Exact (v := v) u k (Cell X k)
  invariant : ∀ k, ∀ q : Posting v, ∀ S : Event q → Event q → Prop, ∀ Y : Execution (Event q) Nat,
    Consistent (ordered (prefixAt u.bytes cold q k) S) Y → Cell X k = Cell Y k
  monotone : ∀ k n, k ≤ n → ∀ d r s t j f a,
    Cell X k d r s t j f a → Cell X n d r s t j f a
  stable : ∀ k, v.Finished k → ∀ n, k ≤ n → Cell X k = Cell X n
  index : ∀ k n d r s t j f a s' t' i g b,
    Cell X k d r s t j f a → Cell X n d r s' t' i g b → ((s,t) = (s',t') ↔ j = i)

theorem tablesOf (eq : Cell X = Cell (execution sch)) : Tables u cold X := by
  have canonical := ((allRuns u cold).2 p).2.1
  constructor
  · rw [eq]; exact canonical.outputs
  · intro k q S Y other
    rw [eq,(unorderedFinite u cold other).1]
    exact canonical.invariant k q (_root_.W2.Stream.history u.bytes cold q k)
      ((_root_.W2.Stream.allCuts u.bytes cold q).2.1 k)
  · rw [eq]; exact canonical.monotone
  · rw [eq]; exact canonical.stable
  rw [eq]; exact canonical.index

theorem tables {R : Event p → Event p → Prop}
    (ok : Consistent (ordered (program sch) R) X) : Tables u cold X :=
  tablesOf u cold (unordered u cold ok)

#assert_proof_axioms uniqueEmit
#assert_proof_axioms fetchFixed
#assert_proof_axioms cellEq
#assert_proof_axioms cutEq
#assert_proof_axioms unorderedFinite
#assert_proof_axioms unordered
#assert_proof_axioms unorderedActive
#assert_proof_axioms tablesOf
#assert_proof_axioms tables
#print axioms tables
end Q1.Progress.Output.Dispatch.Late.Night.AM
