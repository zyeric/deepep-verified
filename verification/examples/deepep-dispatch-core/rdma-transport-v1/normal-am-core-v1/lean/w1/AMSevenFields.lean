import AMFieldSplit
import AMSevenDeps

/-! Reuse the seven-ticket endpoint. The same token, posting and
X word expose an edge that the earlier all-fields Paths contract
insisted on and the field-specific result no longer needs. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting Ended Event load pull take stage emit fetch byCut)
open Entrance Independent
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
local notation "maskX" => _root_.W2.Mask.execution

section
variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def Readout (p : Posting v) (X : Execution (Event p) Nat) (e : Ended v) (a : Nat) :=
  X.readValue (load p e.issue (.x 7)) = a ∧
  X.readValue (pull p e.issue (.x 7)) = a ∧
  X.readValue (take p e (.x 7)) = a ∧
  X.readValue (stage p e 7) = a ∧
  X.readValue (fetch p e (.x 7)) = a

theorem readout (e : Ended v) (a : Nat)
    (value : (least sch (steps u cold p)).readValue (fetch p e (.x 7)) = a)
    (k : Nat) (done : e.last < k) :
    Readout p (maskX (least sch (steps u cold p)) (byCut sch k)) e a := by
  have path := (atCut u cold p e done).snapshot.route (.x 7) (.inr ⟨7,rfl,rfl⟩)
  have seen : e.issue.word u.bytes (.x 7) = a := path.snapshot.loaded.symm.trans value
  exact ⟨path.landing.loaded.trans seen,path.bufferRead.loaded.trans seen,
    path.slotRead.loaded.trans seen,(path.tileRead 7 rfl).loaded.trans seen,value⟩

end

theorem sevenFields :
    ∃ m, ∃ h : Q1.Progress.Evening.Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Endpoint z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∀ p : Posting good,
        let s := _root_.W2.Stream.trace Independent.payload.bytes h.cold p
        let X := least s (steps Independent.payload h.cold p)
        ∃ j, Cell X = Visible z ∧ Cell X m = specification Independent.payload ∧
          Cell X m 0 1 0 6 j (.x 7) 26 ∧
          ∃ e : Ended good, e.last < m ∧ e.issue.d = 0 ∧ e.issue.r = 1 ∧
            e.issue.item.key B = (0,6) ∧ e.dest = (0,1,j) ∧
            Deps.Broken Independent.payload h.cold p (flow Independent.payload h.cold p)
              e (.idx 0) 7 (.x 7) (take p e (.idx 0)) (emit p e (.x 7)) ∧
            Separation Independent.payload h.cold p e ∧
            ∀ k, e.last < k → Readout p (maskX X (byCut s k)) e 26 := by
  obtain ⟨m,h,first,main,accept,answer,all⟩ := Deps.sevenDeps
  refine ⟨m,h,first,main,accept,answer,?_⟩
  intro p
  obtain ⟨j,shared,_⟩ := all p
  obtain ⟨same,full,cell⟩ := shared (steps Independent.payload h.cold p)
  refine ⟨j,same,full,cell,?_⟩
  obtain ⟨e,inside,d,r,key,dest,value⟩ := cell
  exact ⟨e,inside,d,r,key,dest,(Deps.sample Independent.payload h.cold p e).index,
    separate Independent.payload h.cold p e,readout Independent.payload h.cold p e 26 value⟩

#assert_proof_axioms readout
#assert_proof_axioms sevenFields
#print axioms sevenFields
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
