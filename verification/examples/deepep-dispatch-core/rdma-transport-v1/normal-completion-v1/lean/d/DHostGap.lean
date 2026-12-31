import DHostWeak
import DHostAppend

/-! Removing a single completion premise can leave the device result
intact but fail to determine the host copy. These are statements about
the specified graph model. They do not assert that a GPU permits the
illustrated executions, or that this particular handoff is necessary
when some other causal path is available. -/
namespace Q1.Progress.Output.DHost.Gap
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open Direct (Row Map)
open _root_.Q1.Progress.Output.DHost.Append (Node host mapping)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A} {x : Row v d n} {f : F} {old : E}

theorem atCopy (off : Drop) (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) (x : Row v d n) (f : F) (i : E) :
    let g := execution off P X m x f i
    g.readsFrom (sample (host E) x f) = .keep i ∧
      g.readValue (sample (host E) x f) = P.writeValue i := by
  change Node.keep (choose m x f i x.r (x.item.row B d x.r) f) = Node.keep i ∧
    P.writeValue (choose m x f i x.r (x.item.row B d x.r) f) = P.writeValue i
  rw [choose,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

theorem elsewhere (off : Drop) (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) (x : Row v d n) (f : F) (i : E)
    (r : R) (k : Nat) (g : F) (other : (r,k,g) ≠ (x.r,x.item.row B d x.r,f)) :
    let y := execution off P X m x f i
    let z := Append.execution P X m
    y.readsFrom (.copy r k g) = z.readsFrom (.copy r k g) ∧
      y.readValue (.copy r k g) = z.readValue (.copy r k g) := by
  change Node.keep (choose m x f i r k g) = Node.keep (m.write (.output r k g) 0) ∧
    P.writeValue (choose m x f i r k g) = P.writeValue (m.write (.output r k g) 0)
  rw [choose,ite_eq_right other]
  exact ⟨rfl,rfl⟩

structure Failure (off : Drop) (P : Program E A Nat) (X : Execution E Nat)
    (m : Map v d n E A) (x : Row v d n) (f : F) (old : E) : Prop where
  ok : Consistent (program off P m) (execution off P X m x f old)
  aligned : Cell (program off P m) (mapping m) (host E) x f
  cover : Covers (program off P m) (execution off P X m x f old) (mapping m) x f
  ack : (execution off P X m x f old).readsFrom .wait = .signal
  code : (execution off P X m x f old).readValue .wait = 1
  older : X.coherence old (m.writer x (.output f))
  picked : (execution off P X m x f old).readsFrom (sample (host E) x f) = .keep old
  wrong : (execution off P X m x f old).readsFrom (sample (host E) x f) ≠
    (mapping m).writer x (.output f)
  stale : (execution off P X m x f old).readValue (sample (host E) x f) = P.writeValue old
  noEdge : ¬ (execution off P X m x f old).cause
    ((mapping m).writer x (.output f)) (sample (host E) x f)

theorem failure (off : Drop) (h : Inventory P X m) (alt : Alternative P m x f old) :
    Failure off P X m x f old := by
  have chosen := atCopy off P X m x f old
  refine ⟨consistent off h alt,⟨(Append.live P m _ _ f).mpr ⟨x.item,x.actual,rfl⟩,rfl⟩,
    Append.coversAt h (Y := execution off P X m x f old) (fun _ _ co => co) x f,
    rfl,rfl,prior h alt,chosen.1,?_,chosen.2,?_⟩
  · intro eq
    exact alt.different (Node.keep.inj (chosen.1.symm.trans eq))
  · intro edge
    exact edge.2.mp True.intro

theorem missingScope (h : Inventory P X m) (alt : Alternative P m x f old) :
    Failure .scope P X m x f old ∧
    let p := program .scope P m
    p.programOrder (.keep (m.writer x (.output f))) .signal ∧ p.release .signal ∧
    p.acquire .wait ∧ ¬ p.scopeCompatible .signal .wait ∧
    p.programOrder .wait (sample (host E) x f) := by
  obtain ⟨lo,rel,acq,scope,hi⟩ := oneDrop .scope P m (m.writer x (.output f))
    x.r (x.item.row B d x.r) f
  exact ⟨failure .scope h alt,lo.mpr (by decide),rel.mpr (by decide),acq.mpr (by decide),
    fun claim => scope.mp claim rfl,hi.mpr (by decide)⟩

theorem ambiguous (off : Drop) (h : Inventory P X m) (alt : Alternative P m x f old) :
    let fresh := execution off P X m x f (m.writer x (.output f))
    let stale := execution off P X m x f old
    Consistent (program off P m) fresh ∧ Consistent (program off P m) stale ∧
    fresh.coherence = stale.coherence ∧ fresh.cause = stale.cause ∧
    fresh.readsFrom (sample (host E) x f) ≠ stale.readsFrom (sample (host E) x f) ∧
    (fresh.readValue = stale.readValue ↔ P.writeValue (m.writer x (.output f)) = P.writeValue old) := by
  have now := atCopy off P X m x f (m.writer x (.output f))
  have thenOld := atCopy off P X m x f old
  refine ⟨consistentOf off h x f _ (h.write x f) (h.store x f),consistent off h alt,rfl,rfl,?_,?_,?_⟩
  · intro eq
    exact alt.different (Node.keep.inj (thenOld.1.symm.trans (eq.symm.trans now.1)))
  · intro same
    exact now.2.symm.trans ((congrFun same (sample (host E) x f)).trans thenOld.2)
  · intro same
    funext i
    cases i with
    | keep | signal | wait => rfl
    | copy r k g =>
      by_cases eq : (r,k,g) = (x.r,x.item.row B d x.r,f)
      · simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact now.2.trans (same.trans thenOld.2.symm)
      · exact (elsewhere off P X m x f _ r k g eq).2.trans
          (elsewhere off P X m x f _ r k g eq).2.symm

theorem againstFetch (off : Drop) (h : Inventory P X m) (alt : Alternative P m x f old)
    (read : P.access (m.read x (.output f)) = .read)
    (device : X.readsFrom (m.read x (.output f)) = m.writer x (.output f)) :
    let g := execution off P X m x f old
    g.readsFrom ((mapping m).read x (.output f)) = (mapping m).writer x (.output f) ∧
    g.readsFrom (sample (host E) x f) ≠ g.readsFrom ((mapping m).read x (.output f)) ∧
    (g.readValue (sample (host E) x f) = g.readValue ((mapping m).read x (.output f)) ↔
      P.writeValue old = P.writeValue (m.writer x (.output f))) := by
  have failed := failure off h alt
  have value := (h.ok.valueAgreement read).trans (congrArg P.writeValue device)
  have rf := congrArg Node.keep device
  exact ⟨rf,fun eq => failed.wrong (eq.trans rf),
    ⟨fun eq => failed.stale.symm.trans (eq.trans value),
      fun eq => failed.stale.trans (eq.trans value.symm)⟩⟩

#assert_proof_axioms atCopy
#assert_proof_axioms elsewhere
#assert_proof_axioms failure
#assert_proof_axioms missingScope
#assert_proof_axioms ambiguous
#assert_proof_axioms againstFetch
#print axioms atCopy
#print axioms elsewhere
#print axioms failure
#print axioms missingScope
#print axioms ambiguous
#print axioms againstFetch
end Q1.Progress.Output.DHost.Gap
