import AHAddress

/-! The input mask and absolute source token in the original
ordered launch are fixed by the receipt. Dense channel-local tickets,
global stream ordinals, and local warp numbers need not agree. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Address
open N9.ForwarderBatch (RecordImage decodePrefix)
open NativeVote (Index Receipt CompleteReceipt)
variable {l : Launch} {token : Nat} {h : Index} {v' : Run (l.slice c)}

def original (l : Launch) (c : D) (s : S) (t : Nat) := (l.slice c).first s + t
def ordinal (l : Launch) (c d : D) (s : S) (j : Nat) :=
  (if c = 0 then 0 else (l.slice 0).total d s) + j

theorem split (hit : token ∈ (l.slice c).tokens d s) :
    original l c s token < l.length s ∧
    (c = 0 ↔ original l c s token < l.cut s) := by
  have bound := (((l.slice c).mem d s token).mp hit).1
  rcases two c with rfl|rfl <;> simp [original,Launch.slice,Launch.split] at bound ⊢ <;> omega

theorem packet (l : Launch) (hi : j < (l.slice c).total d s) :
    (l.packets d s)[ordinal l c d s j]? = ((l.slice c).records d s)[j]? := by
  rw [←l.append_records d s]
  have count : ((l.slice 0).records d s).length = (l.slice 0).total d s := by
    simp [Input.records,Input.total]
  rcases two c with rfl|rfl
  · have le : j < ((l.slice 0).records d s).length := by rw [count]; exact hi
    simp [ordinal,List.getElem?_append_left le]
  have le : ((l.slice 0).records d s).length ≤ (l.slice 0).total d s + j := by omega
  simp [ordinal,List.getElem?_append_right le,count]

theorem image (hit : token ∈ (l.slice c).tokens d s) :
    let j := (l.slice c).ticket d s token
    let pos := original l c s token
    (l.packets d s)[ordinal l c d s j]? = some ⟨s,pos,(l.mask s d pos).val⟩ := by
  intro j pos
  rw [packet l ((l.slice c).ticket_lt hit)]
  simp only [Input.records,List.getElem?_map,List.getElem?_eq_getElem ((l.slice c).ticket_lt hit),
    (l.slice c).lookup hit,Option.map_some]
  rfl

structure Binding (l : Launch) (c d : D) (s : S) (j : Nat) (h : Index) : Prop where
  selected : h.token ∈ (l.slice c).tokens d s
  ticket : (l.slice c).ticket d s h.token = j
  bounds : original l c s h.token < l.length s
  channel : c = 0 ↔ original l c s h.token < l.cut s
  mask : (l.mask s d (original l c s h.token)).val ≠ 0
  image : (l.packets d s)[ordinal l c d s j]? =
    some ⟨s,original l c s h.token,(l.mask s d (original l c s h.token)).val⟩
  warp : h.warp.val = h.token % 7
  row : ∀ r, ((l.slice c).cfg d r).routed s j =
    (l.mask s d (original l c s h.token)).val.testBit r.val
  prefixWords : ∀ r, let w := l.words c d r s
    w.ready ∧ w.remaining = (l.slice c).total d s ∧
    decodePrefix w.rdmaStart + j = ordinal l c d s j ∧
    decodePrefix w.nvlEnd - decodePrefix w.nvlStart = (l.slice c).rowCount d r s
  address : ∀ r, Layout.address l c d (Layout.forwarder c r) s =
    (spec (l.slice c) c d s).key.report r

theorem binding (receipt : Receipt v' d s i j h) : Binding l c d s j h := by
  have wrap := receipt.wrap
  have hit := (receipt.all (j-4) ⟨by omega,by omega⟩).2.2.1.token
  obtain ⟨bound,channel⟩ := split hit
  refine ⟨hit,receipt.ticket,bound,channel,(((l.slice c).mem d s _).mp hit).2,
    ?_,rfl,?_,?_,layoutKey l c d s⟩
  · rw [←receipt.ticket]; exact image hit
  · intro r; rw [←receipt.ticket]; exact (l.slice c).routed r hit
  intro r w
  obtain ⟨ready,_,count,_,rows⟩ := l.rebase c d r s
  refine ⟨ready,count,?_,rows⟩
  simp [w,Launch.words,ordinal,Input.encode,decodePrefix]
  omega

theorem readBinding (receipt : Receipt v' d s i j h)
    {poll write saved} (access : NativeVote.Row v' d s r h.issue h.amount poll write saved) :
    v'.event d r write = some (.batchStore (localReport (l.slice c) d s r) saved) ∧
      label c (localReport (l.slice c) d s r) = Layout.address l c d (Layout.forwarder c r) s := by
  exact ⟨access.store.event,(normalized _ _ _ _ _).trans ((binding receipt).address r).symm⟩

#assert_proof_axioms packet
#assert_proof_axioms binding
#assert_proof_axioms readBinding
end Address
end Q1.Progress.CreditBridge.Lift
