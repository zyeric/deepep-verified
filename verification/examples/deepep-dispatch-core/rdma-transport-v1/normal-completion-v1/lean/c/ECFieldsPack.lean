import ECFieldsDirect

/-! Optional source provider for an ordinary, uncached logical input.
Indices 0..1535 and 1536..1543 name individual bytes, 1544..1547
name **64-bit** ID cells, and 1548..1551 name weight bit strings.
These indices are not byte offsets in the 1584-byte transported row.
The domain word comes from the source identity, not an operand read. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace EveningC.Fields
open CommVerify.DeepEP.Normal hiding D Input Lane
open CommVerify.EventGraph
open Q1.Progress Q1.Progress.Output
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

def sourceCell : F → Nat → Prop
  | .x w, i => 4*w.val ≤ i ∧ i < 4*w.val + 4
  | .domain, _ => False
  | .mask, i => 1536 ≤ i ∧ i < 1544
  | .idx k, i => i = 1544+k.val
  | .weight k, i => i = 1548+k.val

theorem inputRegion (i : Nat) : (∃ f, sourceCell f i) ↔ i < 1552 := by
  constructor
  · rintro ⟨f,h⟩
    cases f <;> simp only [sourceCell] at h <;> omega
  intro h
  by_cases hx : i < 1536
  · refine ⟨.x ⟨i / 4,by omega⟩,?_⟩
    change 4 * (i / 4) ≤ i ∧ i < 4 * (i / 4) + 4
    omega
  by_cases hm : i < 1544
  · exact ⟨.mask,by change 1536 ≤ i ∧ i < 1544; omega⟩
  by_cases hi : i < 1548
  · exact ⟨.idx ⟨i - 1544,by omega⟩,by change i = 1544 + (i - 1544); omega⟩
  exact ⟨.weight ⟨i - 1548,by omega⟩,by change i = 1548 + (i - 1548); omega⟩

private theorem maskLocal {u v : Nat → Nat}
    (same : ∀ i, sourceCell .mask i → u i = v i) : Nvl.Pack.mask u = Nvl.Pack.mask v := by
  have h (i) (bound : 1536 ≤ i ∧ i < 1544) := same i bound
  simp only [Nvl.Pack.mask,h 1536 (by decide),h 1537 (by decide),
    h 1538 (by decide),h 1539 (by decide),h 1540 (by decide),
    h 1541 (by decide),h 1542 (by decide),h 1543 (by decide)]

private theorem topLocal (s : S) {u v : Nat → Nat} {b i : Nat}
    (lo : 1544 ≤ b) (atCell : 1544 + (b-1544)/4 = i) (same : u i = v i) :
    Nvl.Pack.wire s u b = Nvl.Pack.wire s v b := by
  simp only [Nvl.Pack.wire,ite_eq_right (show ¬ b < 1536 by omega),
    ite_eq_right (show ¬ b < 1540 by omega),ite_eq_right (show ¬ b < 1544 by omega),
    atCell,same]

theorem wireLocal (s : S) {u v : Nat → Nat} {f : F}
    (same : ∀ i, sourceCell f i → u i = v i) (z : Fin 4) :
    Nvl.Pack.wire s u (byte f z).val = Nvl.Pack.wire s v (byte f z).val := by
  cases f with
  | x w =>
    have small : (byte (.x w) z).val < 1536 := by
      change 4*w.val + z.val < 1536
      omega
    simp only [Nvl.Pack.wire,ite_eq_left small]
    apply same
    change 4*w.val ≤ 4*w.val+z.val ∧ 4*w.val+z.val < 4*w.val+4
    omega
  | domain =>
    change Nvl.Pack.wire s u (1536+z.val) = Nvl.Pack.wire s v (1536+z.val)
    simp only [Nvl.Pack.wire,ite_eq_right (show ¬ 1536+z.val < 1536 by omega),
      ite_eq_left (show 1536+z.val < 1540 by omega)]
  | mask =>
    change Nvl.Pack.wire s u (1540+z.val) = Nvl.Pack.wire s v (1540+z.val)
    simp only [Nvl.Pack.wire,ite_eq_right (show ¬ 1540+z.val < 1536 by omega),
      ite_eq_right (show ¬ 1540+z.val < 1540 by omega),
      ite_eq_left (show 1540+z.val < 1544 by omega),maskLocal same]
  | idx k =>
    change Nvl.Pack.wire s u (1544+4*k.val+z.val) = Nvl.Pack.wire s v (1544+4*k.val+z.val)
    exact topLocal s (by omega) (by omega) (same (1544+k.val) rfl)
  | weight k =>
    change Nvl.Pack.wire s u (1560+4*k.val+z.val) = Nvl.Pack.wire s v (1560+4*k.val+z.val)
    exact topLocal s (by omega) (by omega) (same (1548+k.val) rfl)

def assembled (s : S) (u : Nat → Nat) (f : F) :=
  Nvl.decode (fun z => Nvl.Pack.wire s u (byte f z).val)

theorem assembledFrom (s : S) (pad : Chain.Row) {u v : Nat → Nat} {f : F}
    (same : ∀ i, sourceCell f i → u i = v i) :
    assembled s u f = Chain.unpack (Chain.packed s v pad) f := by
  apply fromBytes (b := fun z => Nvl.Pack.wire s u (byte f z).val)
  intro z
  rw [Chain.packed,ite_eq_left (useful _ _)]
  exact wireLocal s same z

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Direct.Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {x : Direct.Row v d n} {f : F}
  {addr : S → Nat → Nat → A} {load : Nat → E}

def inputAt (addr : S → Nat → Nat → A) (x : Direct.Row v d n) :=
  addr x.item.source (x.item.key B).2

/-- The input locations and load event identifiers belong to the given
program. Initialization may have several representatives. No distinguished
one is presumed to supply a read. -/
structure Cells (P : Program E A Nat) (a : Direct.Bytes B d)
    (x : Direct.Row v d n) (f : F) (addr : S → Nat → Nat → A) (load : Nat → E) : Prop where
  read : ∀ i, sourceCell f i → P.access (load i) = .read ∧
    P.address (load i) = inputAt addr x i
  immutable : ∀ i, sourceCell f i → ∀ w, P.access w = .write → P.address w = inputAt addr x i →
    P.initializes w ∧ P.writeValue w = source a x i

theorem Cells.sourceRead (h : Cells P a x f addr load) (ok : Consistent P X)
    (i : Nat) (use : sourceCell f i) :
    P.initializes (X.readsFrom (load i)) ∧
    P.address (X.readsFrom (load i)) = inputAt addr x i ∧
    X.readValue (load i) = source a x i := by
  obtain ⟨rd,loc⟩ := h.read i use
  have atSource := (ok.rfSameAddress rd).trans loc
  obtain ⟨init,value⟩ := h.immutable i use _ (ok.rfIsWrite rd) atSource
  exact ⟨init,atSource,(ok.valueAgreement rd).trans value⟩

theorem Cells.separate (h : Cells P a x f addr load) (i : Nat) (use : sourceCell f i)
    {w : E} (wr : P.access w = .write) (regular : ¬ P.initializes w) :
    P.address w ≠ inputAt addr x i :=
  fun eq => regular (h.immutable i use w wr eq).1

/-- The store is defined from actual reads. Only those required for this
field have to be connected. If the writer is a remote copy, its own RF
and operand chain must establish the supplied store equation first. -/
theorem Cells.pack (h : Cells P a x f addr load) (ok : Consistent P X) {store : E}
    (encode : P.writeValue store = assembled x.item.source (fun i => X.readValue (load i)) f) :
    P.writeValue store = a.wire x f := by
  refine encode.trans ?_
  exact assembledFrom x.item.source (a.pad x.item.source (x.item.key B).2)
    (f := f) (u := fun i => X.readValue (load i)) (v := source a x)
    (fun i use => (h.sourceRead ok i use).2.2)

theorem packedStores (ok : Consistent P X)
    {read : Direct.Row v d n → Nat → E}
    (inputs : ∀ x f, Cells P a x f addr (read x))
    (encode : ∀ x f, P.writeValue (m.writer x (.rdma f)) =
      assembled x.item.source (fun i => X.readValue (read x i)) f) :
    ∀ x f, P.writeValue (m.writer x (.rdma f)) = a.wire x f :=
  fun x f => (inputs x f).pack ok (encode x f)

#assert_proof_axioms inputRegion
#assert_proof_axioms wireLocal
#assert_proof_axioms assembledFrom
#assert_proof_axioms Cells.sourceRead
#assert_proof_axioms Cells.separate
#assert_proof_axioms Cells.pack
#assert_proof_axioms packedStores
#print axioms packedStores
end EveningC.Fields
