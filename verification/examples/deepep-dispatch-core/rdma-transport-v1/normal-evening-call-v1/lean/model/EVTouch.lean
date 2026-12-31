import EVAnchor

/-! A source occurrence has a fixed carrier event. The relation deliberately
mentions neither the source execution nor the intermediate continuation posting.
The original occurrence cutoff and the target Live cutoff have different clocks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt uniqueLabel)
open Q1.Progress.Evening (Provider)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v w : Pair.Trace B} {m n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q a : Posting w}
    {H : Checks a → z.source.g.E} {Y : Execution (Carrier z a) Nat}
    {X : Execution (Event p) Nat} {T : Execution (Event q) Nat}
    {i j : Event p} {e f : Carrier z a}

local notation "src0" => _root_.W2.Stream.trace u.bytes cold p
local notation "dst0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "graph0" => added z a (Join.guarded u h.cold a m) H
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def Touch (z : Supplied u fit h done) (a : Posting w)
    (cold : v.state 0 = Pair.initial B) (n : Nat) {p : Posting v}
    (i : Event p) (e : Carrier z a) : Prop :=
  byCut (_root_.W2.Stream.trace u.bytes cold p) n i ∧
  ∃ b : Event a, _root_.W2.Stream.label p i = _root_.W2.Stream.label a b ∧ Join.Match z a b e

theorem Touch.same {v' : Pair.Trace B} {init : v'.state 0 = Pair.initial B}
    {p' : Posting v'} {j' : Event p'}
    (left : Touch z a cold n i e) (right : Touch z a init k j' f) (fixed0 : OnGraph z) :
    _root_.W2.Stream.label p i = _root_.W2.Stream.label p' j' ↔ e = f := by
  obtain ⟨_,r,lbl,rhit⟩ := left
  obtain ⟨_,s,lbl',shit⟩ := right
  rw [lbl,lbl',← Join.identity fixed0 rhit shit]
  exact ⟨uniqueLabel a _ _,congrArg (_root_.W2.Stream.label a)⟩

theorem Touch.cut (le : k ≤ n) :
    Touch z a cold k i e ↔ Touch z a cold n i e ∧ byCut src0 k i := by
  refine ⟨fun x => ⟨⟨⟨x.1.1,?_⟩,x.2⟩,x.1⟩,fun x => ⟨x.2,x.1.2⟩⟩
  exact Nat.lt_of_lt_of_le x.1.2 (Nat.mul_le_mul_left 2 le)

theorem Touch.across {r : Event q} (b : Cross.Match u cold h.cold n i r) :
    Touch z a cold n i e ↔ Represents z a r e := by
  constructor
  · rintro ⟨_,x,name0,mapped⟩
    exact ⟨x,b.name.symm.trans name0,mapped⟩
  rintro ⟨x,ar,mapped⟩
  exact ⟨b.left,x,b.name.trans ar,mapped⟩

/-- The actual target event of every retained logical read has a named
writer in the same source cut. Two traces with the same value alone
would not suffice. -/
structure Observes (z : Supplied u fit h done) (a : Posting w)
    (H : Checks a → z.source.g.E) (Y : Execution (Carrier z a) Nat)
    (cold : v.state 0 = Pair.initial B) (n : Nat) {p : Posting v}
    (X : Execution (Event p) Nat) : Prop where
  domain : ∀ i : Event p, (∃ e, Touch z a cold n i e) ↔
    byCut (_root_.W2.Stream.trace u.bytes cold p) n i
  labels : ∀ i e, Touch z a cold n (p := p) i e →
    let s := _root_.W2.Stream.trace u.bytes cold p
    let P := added z a (Join.guarded u h.cold a m) H
    s.access i = P.access e ∧ (s.access i = .write → s.value i = P.writeValue e)
  reads : ∀ i e, Touch z a cold n (p := p) i e →
    (prefixAt u.bytes cold p n).access i = .read →
    let P := added z a (Join.guarded u h.cold a m) H
    let writer := Y.readsFrom e
    Touch z a cold n (X.readsFrom i) writer ∧
      EveningC.Read P Y e writer (X.readValue i) ∧ ∀ l,
      EveningC.Read (maskP P (Live z a l)) (maskX Y (Live z a l)) e writer (X.readValue i) ↔ Live z a l e
  pairs : ∀ i j e f, Touch z a cold n (p := p) i e → Touch z a cold n (p := p) j f →
    let s := _root_.W2.Stream.trace u.bytes cold p
    let P := added z a (Join.guarded u h.cold a m) H
    (i = j ↔ e = f) ∧ (s.addr i = s.addr j ↔ P.address e = P.address f) ∧
    (X.coherence i j ↔ Y.coherence e f) ∧
    (conflict (program s) i j → (X.cause i j ↔ Y.cause e f)) ∧
    (Chain (steps u cold p) i j → X.cause i j ∧ Y.cause e f)

theorem observe (same : Cross.SamePrefix u cold h.cold n X T)
    (view0 : Join.View z a H Y q (steps u h.cold q) T) :
    Observes z a H Y cold n X := by
  constructor
  · intro i
    refine ⟨by rintro ⟨_,hit⟩; exact hit.1,fun active0 => ?_⟩
    obtain ⟨r,b⟩ := same.forward i active0
    obtain ⟨e,mapped⟩ := (view0.events r).mpr b.right.1
    exact ⟨e,(Touch.across b).mpr mapped⟩
  · intro i e hit s P
    obtain ⟨r,b⟩ := same.forward i hit.1
    obtain ⟨acc,written,_⟩ := view0.labels r e ((Touch.across b).mp hit)
    exact ⟨b.access.trans acc,fun wr => b.payload.trans (written (b.access.symm.trans wr))⟩
  · intro i e hit read0 P writer
    obtain ⟨r,b⟩ := same.forward i hit.1
    have image := (Touch.across b).mp hit
    obtain ⟨source,word⟩ := same.reads i r b read0
    have typed : (dst0).access r = .read :=
      (_root_.W2.Mask.rd.mp ((b.kind n).symm.trans read0)).2
    obtain ⟨actual,seen,gate0⟩ := view0.reads r e image typed
    refine ⟨(Touch.across source).mpr actual,?_,fun l => ?_⟩
    · rw [word]
      exact seen
    · rw [word]
      exact (gate0 l).trans ((view0.labels r e image).2.2 l)
  intro i j e f left right s P
  obtain ⟨r,lft⟩ := same.forward i left.1
  obtain ⟨t,rgt⟩ := same.forward j right.1
  have old := same.relations i r j t lft rgt
  obtain ⟨ident,addr,co,cause,_,chain,_⟩ :=
    view0.pairs r t e f ((Touch.across lft).mp left) ((Touch.across rgt).mp right)
  have names : i = j ↔ r = t :=
    ⟨by rintro rfl; exact lft.only rgt,by rintro rfl; exact lft.swap.only rgt.swap⟩
  have conflicts : conflict (program src0) i j ↔ conflict (program dst0) r t := by
    simp only [conflict,EveningC.SerialCut.program,lft.location,rgt.location,lft.access,rgt.access]
  refine ⟨names.trans ident,(lft.alias rgt).trans addr,old.2.2.1.trans co,
    fun c => old.2.1.trans (cause (conflicts.mp c)),?_⟩
  intro link
  have both := chain ((chainAcross same lft rgt).mp link)
  exact ⟨old.2.1.mpr both.1,both.2⟩

#assert_proof_axioms Touch.same
#assert_proof_axioms Touch.cut
#assert_proof_axioms Touch.across
#assert_proof_axioms observe
#print axioms observe
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
