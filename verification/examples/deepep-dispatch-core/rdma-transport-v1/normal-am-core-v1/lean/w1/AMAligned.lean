import AMKernel
import NWUnified

/-! Fix one supplied model z. Each pointwise comparison is about X, with
no substitution for z and no requirement of a successful future in the
open safety theorem. The display of a host read below is guarded by the
actual membership gate. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (F Use XWord)
open CommVerify.EventGraph (Execution Consistent)
open Entrance PrefixData
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting Event issuedRow endedRow fetch emit load pull stage take
  fill byCut active prefixAt)
open EveningC.SerialCut (program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
variable {B : Launch} {v : Pair.Trace B} {m k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider v m} {done : v.Finished m}
    (z : Supplied u fit h done)
    {p : Posting v} {X : Execution (Event p) Nat} {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def Mirrors (k : Nat) (X : Execution (Event p) Nat) :=
  ∀ d, ∀ x : Direct.Row v d m, ∀ t, ∀ l : EveningC.At x t,
    let e := endedRow x l
    let i := issuedRow x
    let P := maskP z.source.g.p (W2.Full.prefixAt z k)
    let Y := maskX z.source.g.x (W2.Full.prefixAt z k)
    let r := z.source.m d
    (t.copy < k → ∀ f : F,
      X.readsFrom (pull p i f) = fill p i f ∧
      W2.Full.ReadAt z k (r.read x (.rdma f)) (X.readValue (load p i f)) ∧
      W2.Full.ReadAt z k (z.source.read d x f) (X.readValue (pull p i f)) ∧
      Y.readsFrom (z.source.read d x f) = z.source.write d x f) ∧
    (t.finish < k → ∀ op : Use, ∀ b : XWord, ∀ f : F,
      X.readsFrom (fetch p e f) = emit p e f ∧
      W2.Full.ReadAt z k (r.read x (.slot op)) (X.readValue (take p e op)) ∧
      W2.Full.ReadAt z k (r.read x (.tile b)) (X.readValue (stage p e b)) ∧
      P.access (r.writer x (.output f)) = .write ∧
      P.writeValue (r.writer x (.output f)) = X.readValue (fetch p e f) ∧
      X.readValue (fetch p e f) = (u.bytes d).value x f)

theorem mirror (data : Aligned z)
    (ok : Consistent (ordered (prefixAt u.bytes h.cold p k) R) X)
    (cover : Covers (prefixAt u.bytes h.cold p k) X.cause) : Mirrors z k X := by
  have aux := restore_cause ((Clocked.serial sch).mask (byCut sch k)) cover ok
  intro d x t l
  obtain ⟨a,b⟩ := data.input k p _ aux d x t l
  constructor
  · intro lt f
    have early : x.item.clock < k := by rw [← l.action]; exact lt
    exact ⟨(_root_.W2.Stream.copyAgreement z aux x early f).1,a lt f⟩
  intro lt op w f
  exact ⟨(_root_.W2.Stream.finishAgreement z aux x l lt op w f).2.2.1,b lt op w f⟩

def Returns (X : Execution (Event p) Nat) :=
  ∀ k, m ≤ k → Cell X k = specification u ∧ Online.packed v k = (m,.accepted) ∧
    ∀ d r s t f,
      ((¬ ∃ j a, Cell X k d r s t j f a) ↔ Lookup.answer z.observers d r s t f = none) ∧
      ∀ a, (∃ j, Cell X k d r s t j f a) ↔ Lookup.answer z.observers d r s t f = some a

theorem returns (main : Endpoint z) (agree : Cell X = Visible z) : Returns z X := by
  intro k le
  have fin := (main.progress.first.iff h.cold k).mp le
  rw [agree]
  exact ⟨main.exact k le,(main.schedule k).1.mpr le,fun d r s t f =>
    ⟨main.data.absent k fin d r s t f,main.data.readback k fin d r s t f⟩⟩

theorem viaCells (data : Aligned z) (tabs : Tables u h.cold X) : Cell X = Visible z := by
  funext n d r s t j f a
  exact propext (((tabs.outputs n).1 d r s t j f a).trans
    ((data.computed n).1 d r s t j f a).symm)

structure Linked (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) : Prop where
  run : LocalRun u h.cold R X
  operands : Paths u h.cold R X
  cells : Cell X = Visible z
  stages : ∀ k, Mirrors z k X
  host : Returns z X

theorem linked (main : Endpoint z) (g : Generates u h.cold p R)
    (ok : Consistent (ordered (program sch) R) X) : Linked z R X := by
  obtain ⟨run,path⟩ := paths u h.cold g ok
  have agree := viaCells z main.data run.toTables
  have cov : Covers (program sch) X.cause :=
    fun i j step => (generated u h.cold g i j step).causal ok
  exact ⟨run,path,agree,fun n =>
    mirror z (k := n) (R := restricted R (byCut sch n))
      (X := maskX X (byCut sch n)) main.data (run.cuts n) (cov.mask (byCut sch n)),
    returns z main agree⟩

/-- The declaration does not bind an existential Endpoint inside the
execution quantifiers. Every field has the same z. -/
structure AllAt : Prop where
  endpoint : Endpoint z
  finite : ∀ k, ∀ q : Posting v, ∀ S, ∀ Y : Execution (Event q) Nat,
    Consistent (ordered (prefixAt u.bytes h.cold q k) S) Y →
      Cell Y k = Visible z k ∧
      (Covers (prefixAt u.bytes h.cold q k) Y.cause → Mirrors z k Y)
  any : ∀ q : Posting v, ∀ S, ∀ Y : Execution (Event q) Nat,
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes h.cold q)) S) Y →
    Cell Y = Visible z ∧ Returns z Y ∧ (Generates u h.cold q S → Linked z S Y)
  activeOnly : ∀ q : Posting v, ∀ S, ∀ Y : Execution (Event q) Nat,
    let s := _root_.W2.Stream.trace u.bytes h.cold q
    Consistent (maskP (ordered (program s) S) (active s)) Y →
    Cell Y = Visible z ∧ Returns z Y ∧
      (Generates u h.cold q (restricted S (active s)) → Linked z (restricted S (active s)) Y)
  certified : ∀ q : Posting v, ∀ Y : Execution (Event q) Nat,
    let s := _root_.W2.Stream.trace u.bytes h.cold q
    let rel := guarded u h.cold q
    Consistent (ordered (program s) rel) Y →
      Linked z rel Y ∧ FamilyAt u h.cold rel Y
  existsLocal : ∀ q : Posting v,
    let s := _root_.W2.Stream.trace u.bytes h.cold q
    let rel := links u h.cold q
    Linked z rel (least s rel) ∧ FamilyAt u h.cold rel (least s rel)

theorem allAt (main : Endpoint z) : AllAt z := by
  have base (q : Posting v) (S) (Y : Execution (Event q) Nat)
      (ok : Consistent (ordered (program (_root_.W2.Stream.trace u.bytes h.cold q)) S) Y) :
      Cell Y = Visible z ∧ Returns z Y ∧ (Generates u h.cold q S → Linked z S Y) := by
    have same := viaCells z main.data (tables u h.cold ok)
    exact ⟨same,returns z main same,fun g => linked z main g ok⟩
  refine ⟨main,?_,base,?_,?_,?_⟩
  · intro n q S Y ok
    have e := (unorderedFinite u h.cold ok).2
    refine ⟨?_,mirror z main.data ok⟩
    funext d r s t j f a
    exact propext ((e.1 d r s t j f a).trans ((main.data.computed n).1 d r s t j f a).symm)
  · intro q S Y s ok
    rw [ordered_mask,active_order] at ok
    exact base q _ Y ok
  · intro q Y s rel ok
    exact ⟨linked z main (guardedGenerate u h.cold q) ok,(guardedRun u h.cold ok).2.2⟩
  intro q s rel
  have gen := linksGenerate u h.cold q
  obtain ⟨run,_,fam,_⟩ := leastRun u h.cold gen (linksSub u h.cold q)
  exact ⟨linked z main gen run.valid,fam⟩

#assert_proof_axioms mirror
#assert_proof_axioms returns
#assert_proof_axioms viaCells
#assert_proof_axioms linked
#assert_proof_axioms allAt
#print axioms allAt
end Q1.Progress.Output.Dispatch.Late.Night.AM
