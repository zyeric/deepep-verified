import AMAcrossPhases
import AMCellIncomparable

/-! At the first landing, two distinct covered writers are already
incomparable in the actual canonical graph. No copy event is needed.
The old cell order survives the extension by the device graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F XWord)
open _root_.W2.Stream (Event Posting pack)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

variable {B : Launch} {v w : Pair.Trace B} {n m k : Nat} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q : Posting w}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "model0" => W2.Rise.model u fit h done

theorem GraphTransfers.seed (t : GraphTransfers z n cold p q) :
    ∃ X : Execution (Event p) Nat, ∃ Y : Execution (Event q) Nat,
      GraphLift z n cold X Y := by
  obtain ⟨_,_,Y,pair,_⟩ := t.full _ _ (FieldOrder.self u cold p) (canonical u cold p).1.valid
  exact ⟨_,Y,pair⟩

section
variable (u fit h done)
open EveningC.Reference (mapping time writeTime start)

theorem landingNoCause (x : Direct.Row w d m) (f g : F) :
    ¬ (model0).source.g.x.cause (((model0).source.m d).writer x (.rdma f))
      (((model0).source.m d).writer x (.rdma g)) := by
  intro edge
  let a := mapping w d m
  have old := (Channel.cellCause_iff u fit h done
    (a.writer x (.rdma f)) (a.writer x (.rdma g))).mp edge
  change EveningC.SerialCut.lt (time h.cold ((mapping w d m).writer x (.rdma f)))
    (time h.cold ((mapping w d m).writer x (.rdma g))) at old
  rw [writeTime,writeTime] at old
  exact EveningC.SerialCut.irrefl (start h.cold x (.rdma f)) old
end

theorem landingDistinct (fixed0 : OnGraph z) (q : Posting w)
    (x : Channel.Visit w d m) (f g : F) (ne : f ≠ g) :
    (z.source.m d).writer x.row (.rdma f) ≠ (z.source.m d).writer x.row (.rdma g) := by
  let a : Channel.Port w m := ⟨d,x,.data (.rdma f)⟩
  let b : Channel.Port w m := ⟨d,x,.data (.rdma g)⟩
  intro eq
  have same : pack q x.issue f = pack q x.issue g :=
    (Channel.sameStore h.cold q fixed0.apart a b).mpr eq
  cases same
  exact ne rfl

theorem GraphLift.landingPair (lift : GraphLift model0 n cold X Y)
    (le : k ≤ n) (x : Channel.Visit w d m) (early : x.clock.land < k)
    (f g : F) (ne : f ≠ g) :
    let a := ((model0).source.m d).writer x.row (.rdma f)
    let b := ((model0).source.m d).writer x.row (.rdma g)
    ∃ i j : Event p, InBoth model0 cold k q i a ∧ InBoth model0 cold k q j b ∧
      i ≠ j ∧ ¬ (model0).source.g.x.cause a b ∧ ¬ (model0).source.g.x.cause b a := by
  have ord := x.line.ordered
  have packed : x.clock.pack < k := by omega
  obtain ⟨i,left,_,l⟩ := lift.original.landing lift.fixed le x packed f
  obtain ⟨j,right,_,r⟩ := lift.original.landing lift.fixed le x packed g
  have apart := landingDistinct lift.fixed q x f g ne
  exact ⟨i,j,⟨left,(l k).2.mpr early⟩,⟨right,(r k).2.mpr early⟩,
    fun eq => apart ((left.injective right lift.fixed).mp eq),
    landingNoCause u fit h done x.row f g,landingNoCause u fit h done x.row g f⟩

#assert_proof_axioms GraphTransfers.seed
#assert_proof_axioms landingNoCause
#assert_proof_axioms landingDistinct
#assert_proof_axioms GraphLift.landingPair
#print axioms GraphLift.landingPair
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
