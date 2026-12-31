import O1Commit

/-! Exact regular output write set of one prefix under Direct.Memory.
Addresses outside the output map are not quantified. Heap content is
only concluded for an actual read, with a supplied initialization value. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace EveningC.Fields
open CommVerify.DeepEP.Normal hiding D Input Lane
open CommVerify.EventGraph
open Q1.Progress Q1.Progress.Output

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Direct.Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {cold : v.state 0 = Pair.initial B}
  (mem : Direct.Memory cold P X m) (ok : Consistent P X)
  (order : Direct.Ordered X m) (ops : Direct.Operations P X m a)

def regularAt (P : Program E A Nat) (w : E) (loc : A) :=
  P.access w = .write ∧ ¬ P.initializes w ∧ P.address w = loc

include mem ok order ops

theorem outputWrite (r : R) (k : Nat) (f : F) (w : E) :
    regularAt P w (m.addr (.output r k f)) ↔
      ∃ x : Direct.Row v d n, x.r = r ∧ x.item.row B d x.r = k ∧
        w = m.writer x (.output f) := by
  constructor
  · rintro ⟨write,reg,loc⟩
    rcases mem.writers r k f w write loc with init|⟨x,g,rfl⟩
    · exact (reg init).elim
    have eq := (mem.emitted ok order ops x g).symm.trans loc
    obtain ⟨reader,row,field⟩ := mem.unique _ _ _ _ _ _ eq
    exact ⟨x,reader,row,by rw [field]⟩
  · rintro ⟨x,rfl,rfl,rfl⟩
    exact ⟨mem.emit x f,mem.regular x f,mem.emitted ok order ops x f⟩

theorem onlyEmitter (x : Direct.Row v d n) (f : F) (w : E) :
    regularAt P w (m.addr (.output x.r (x.item.row B d x.r) f)) ↔
      w = m.writer x (.output f) := by
  rw [outputWrite mem ok order ops]
  constructor
  · rintro ⟨y,reader,row,rfl⟩
    have eq : Direct.cell y (.output f) = Direct.cell x (.output f) := by
      simp only [Direct.cell,Direct.Cell.output.injEq]
      exact ⟨reader,row,trivial⟩
    rw [Direct.rowUnique f eq]
  exact fun eq => ⟨x,rfl,rfl,eq⟩

theorem footprint (r : R) (k : Nat) (f : F) :
    (∃ w, regularAt P w (m.addr (.output r k f))) ↔
      ∃ e, Actual v d r n e ∧ e.row B d r = k := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨x,rfl,row,_⟩ := (outputWrite mem ok order ops r k f w).mp h
    exact ⟨x.item,x.actual,row⟩
  · rintro ⟨e,actual,rfl⟩
    let x : Direct.Row v d n := ⟨r,e,actual⟩
    exact ⟨m.writer x (.output f),(outputWrite mem ok order ops _ _ _ _).mpr ⟨x,rfl,rfl,rfl⟩⟩

theorem completeFootprint (done : Done v n) (r : R) (k : Nat) (f : F) :
    (∃ w, regularAt P w (m.addr (.output r k f))) ↔ k < (keys B d r).length := by
  rw [footprint mem ok order ops]
  constructor
  · rintro ⟨e,actual,rfl⟩
    exact actual.address
  · intro inside
    obtain ⟨e,actual,row,_⟩ := ((result cold done d r).rows k).mp inside
    exact ⟨e,actual,row⟩

/-- This also applies to holes within the allocated extent. The absence
test is by actual destination row, not by the number of consumed items. -/
theorem untouched {r : R} {k : Nat} {f : F}
    (absent : ∀ e, Actual v d r n e → e.row B d r ≠ k)
    {read : E} (rd : P.access read = .read) (loc : P.address read = m.addr (.output r k f)) :
    P.initializes (X.readsFrom read) ∧
    X.readValue read = P.writeValue (X.readsFrom read) := by
  refine ⟨?_,ok.valueAgreement rd⟩
  by_cases init : P.initializes (X.readsFrom read)
  · exact init
  have hit := (footprint mem ok order ops r k f).mp
    ⟨X.readsFrom read,ok.rfIsWrite rd,init,(ok.rfSameAddress rd).trans loc⟩
  obtain ⟨e,actual,row⟩ := hit
  exact (absent e actual row).elim

theorem priorValue {r : R} {k : Nat} {f : F}
    (absent : ∀ e, Actual v d r n e → e.row B d r ≠ k)
    {read : E} (rd : P.access read = .read) (loc : P.address read = m.addr (.output r k f))
    {prior : Nat} (initial : ∀ w, P.initializes w → P.address w = m.addr (.output r k f) →
      P.writeValue w = prior) : X.readValue read = prior := by
  obtain ⟨init,value⟩ := untouched mem ok order ops absent rd loc
  exact value.trans (initial _ init ((ok.rfSameAddress rd).trans loc))

#assert_proof_axioms outputWrite
#assert_proof_axioms onlyEmitter
#assert_proof_axioms footprint
#assert_proof_axioms completeFootprint
#assert_proof_axioms untouched
#assert_proof_axioms priorValue
#print axioms footprint
#print axioms priorValue
end EveningC.Fields
