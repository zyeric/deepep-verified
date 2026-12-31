import AMOpenSame

/-! Eliminate the auxiliary mask on the source side. All statements
remain restricted to matched active events. Recover the lower-cut
output history directly from those reads, including for a single
independently supplied finite X. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Event Posting byCut fetch uniqueLabel reverse receiver)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {B : Launch} {v w : Pair.Trace B} {n k : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "schA" => _root_.W2.Stream.trace u.bytes cold p
local notation "maskX" => _root_.W2.Mask.execution

theorem SamePrefix.flip (h : SamePrefix u cold init n X Y) : SamePrefix u init cold n Y X := by
  refine ⟨fun _ le => (h.records _ le).symm,?_,?_,?_,?_⟩
  · intro j live
    obtain ⟨i,m⟩ := h.backward j live
    exact ⟨i,m.swap⟩
  · intro i live
    obtain ⟨j,m⟩ := h.forward i live
    exact ⟨j,m.swap⟩
  · intro j i a typed
    have read := h.reads i j a.swap ((a.kind n).symm.trans typed)
    exact ⟨read.1.swap,read.2.symm⟩
  intro j i j' i' a b
  obtain ⟨dep,ca,co,cuts⟩ := h.relations i j i' j' a.swap b.swap
  exact ⟨dep.symm,ca.symm,co.symm,fun k => ⟨(cuts k).1.symm,(cuts k).2.symm⟩⟩

theorem unmask (h : SamePrefix u cold init n (maskX X (byCut schA n)) Y) :
    SamePrefix u cold init n X Y := by
  refine ⟨h.records,h.forward,h.backward,h.reads,?_⟩
  intro i j i' j' a b
  obtain ⟨dep,ca,co,_⟩ := h.relations i j i' j' a b
  have cause : X.cause i i' ↔ Y.cause j j' :=
    ⟨fun edge => ca.mp ⟨a.left,b.left,edge⟩,fun edge => (ca.mpr edge).2.2⟩
  have coherent : X.coherence i i' ↔ Y.coherence j j' :=
    ⟨fun edge => co.mp ⟨a.left,b.left,edge⟩,fun edge => (co.mpr edge).2.2⟩
  exact ⟨dep,cause,coherent,fun k =>
    ⟨and_congr (a.stamp k) (and_congr (b.stamp k) cause),
      and_congr (a.stamp k) (and_congr (b.stamp k) coherent)⟩⟩

theorem orderMask (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (n : Nat) (X : Execution (Event p) Nat) :
    InOrder u cold n (maskX X (byCut (_root_.W2.Stream.trace u.bytes cold p) n)) ↔
      InOrder u cold n X :=
  ⟨fun h i j a b edge => h i j a b ⟨a,b,edge⟩,fun h i j a b edge => h i j a b edge.2.2⟩

theorem SamePrefix.cell (h : SamePrefix u cold init n X Y)
    (same : Viability.PairedSame v w n) (le : k ≤ n) {d : D} {r : R} {s : S}
    {t j a : Nat} {f : CommVerify.DeepEP.Normal.F} (hit : Cell X k d r s t j f a) :
    Cell Y k d r s t j f a := by
  obtain ⟨e,early,domain,reader,key,dest,read⟩ := hit
  have done := Nat.lt_of_lt_of_le early le
  let e' := e.across same cold done
  have typed := (receiver (n := n) u.bytes cold p e (.x 0) 0 f).2.2.2.2.mpr done
  obtain ⟨y,atY⟩ := h.forward (fetch p e f) (_root_.W2.Mask.rd.mp typed).1
  have eq : y = fetch q e' f := uniqueLabel q _ _ atY.name.symm
  subst y
  exact ⟨e',early,domain,reader,key,dest,(h.reads _ _ atY typed).2.symm.trans read⟩

theorem SamePrefix.cells (h : SamePrefix u cold init n X Y)
    (same : Viability.PairedSame v w n) (le : k ≤ n) : Cell X k = Cell Y k := by
  funext d r s t j f a
  exact propext ⟨h.cell same le,h.flip.cell (_root_.W2.Stream.reverse same) le⟩

#assert_proof_axioms SamePrefix.flip
#assert_proof_axioms unmask
#assert_proof_axioms orderMask
#assert_proof_axioms SamePrefix.cell
#assert_proof_axioms SamePrefix.cells
#print axioms SamePrefix.cells
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
