import AMContracted
import AMFieldRawExact

/-! Device writer coverage of *every* actual logical read at an arbitrary
cut. The provider write has entered that cut even for a metadata-only
inspection and an early logical output snapshot. A physical read in
that cut is separately gated, never inferred from the logical value. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open EveningC (Read)
open _root_.W2.Stream (Posting Event Issue byCut)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    {z : Supplied u fit h done} {p : Posting v} {tick : Issue v → Nat}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat} {i : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "alt" => raw u.bytes h.cold p tick
local notation "orig" => ordered (program sch) R
local notation "win" => byCut alt k
local notation "live" => W2.Full.prefixAt z k

theorem Port.available (a : Port v n) : a.storeTick ≤ a.readTick := by
  obtain ⟨d,x,t|f⟩ := a
  · have ord := x.line.ordered
    cases t with
    | rdma f => change x.clock.land ≤ x.clock.copy; omega
    | slot op => change x.clock.copy ≤ x.clock.finish; omega
    | tile _ | output _ => exact Nat.le_refl _
  exact Nat.le_refl _

def CoveredRead (z : Supplied u fit h done) {p : Posting v} (k : Nat)
    (X : Execution (Event p) Nat) (i : Event p) :=
  let L := W2.Full.prefixAt z k
  let P := maskP z.source.g.p L
  let Y := maskX z.source.g.x L
  ∃ w, Image p z.source (X.readsFrom i) w ∧
    (∀ w', Image p z.source (X.readsFrom i) w' → w' = w) ∧
    P.access w = .write ∧ P.writeValue w = X.readValue i ∧
    ((Inspects i ∧ ¬ ∃ e, Image p z.source i e) ∨
      ∃ a : Port v n, a.rd p = i ∧ a.write z.source = w ∧
        (L (a.read z.source) ↔ a.ready k) ∧
        (a.ready k → Read P Y (a.read z.source) w (X.readValue i)))

theorem origin (main : Endpoint z) (host : HostSource z) (fx : Fixed p z.source h.cold)
    (run : LocalRun u h.cold R X) (on0 : win i) (rd : (sch).access i = .read) :
    CoveredRead z k X i := by
  rcases (reads h.cold done p u i).mp rd with ⟨a,rfl⟩|check
  · have l := (a.logical run).1
    have r := (a.physical z.source).1
    have gates := a.gates z p tick main host k
    have entered := gates.device.mpr (Nat.lt_of_le_of_lt a.available (gates.readAt.mp on0))
    have src : Image p z.source (X.readsFrom (a.rd p)) (a.write z.source) := by
      rw [l.source]; exact .wr a
    refine ⟨a.write z.source,src,fun _ b => (fx.exactPair _ _ _ _ b src).mp rfl,
      _root_.W2.Mask.wr.mpr ⟨entered,r.write⟩,r.stored.trans l.loaded.symm,
      .inr ⟨a,rfl,rfl,gates.sample.trans ⟨And.right,fun yes => ⟨on0,yes⟩⟩,?_⟩⟩
    intro ready
    rw [l.loaded]
    exact Cross.readAt main r (gates.sample.mpr ⟨on0,ready⟩)
  obtain ⟨d,x,pair,wr,_,data,gate,_⟩ := inspect main host run check
  let a : Port v n := ⟨d,x,.data (.rdma .mask)⟩
  have src : Image p z.source (X.readsFrom i) (a.write z.source) := by
    rw [pair.source]; exact .wr a
  exact ⟨_,src,fun _ b => (fx.exactPair _ _ _ _ b src).mp rfl,
    _root_.W2.Mask.wr.mpr ⟨gate tick k on0,wr⟩,data,
    .inl ⟨check,fun hit => ((fx.domain i).mp hit).2 check⟩⟩

/-- No common extension of independent restrictions is required. -/
theorem sourceAt (main : Endpoint z) (host : HostSource z) (fx : Fixed p z.source h.cold)
    (fixed0 : FixedReads (maskP orig win) alt X) (rd : (maskP orig win).access i = .read) :
    CoveredRead z k X i := by
  have run := (FieldOrder.canonical u h.cold p).1
  obtain ⟨inside0,get⟩ := _root_.W2.Mask.rd.mp rd
  have other := origin main host fx run inside0 get
  have new := fixed0 i rd
  have old := run.reads i get
  unfold CoveredRead at other ⊢
  rw [new.source,new.loaded]
  rw [old.source,old.loaded] at other
  exact other

theorem forcedAt (main : Endpoint z) (fx : Fixed p z.source h.cold)
    (sep : Separates z.source) (byRead : ByRead p tick)
    {j : Event p} {e f : z.source.g.E} (a : Image p z.source i e)
    (b : Image p z.source j f) (whenJ : win j) (here : live f)
    (edge : FieldOrder.Forced p (maskP (ordered (program sch)
      (FieldOrder.steps u h.cold p)) win) i j) : (maskX z.source.g.x live).cause e f := by
  have path := (FieldOrder.rawCause u h.cold p tick byRead whenJ).mp edge
  have order := chainDevice done fx sep a b path
  exact ⟨main.data.timing.family.past k e f order here,here,order⟩

#assert_proof_axioms Port.available
#assert_proof_axioms origin
#assert_proof_axioms sourceAt
#assert_proof_axioms forcedAt
#print axioms sourceAt
#print axioms forcedAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
