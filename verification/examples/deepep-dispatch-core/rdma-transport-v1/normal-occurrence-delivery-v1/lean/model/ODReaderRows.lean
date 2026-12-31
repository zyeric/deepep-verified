import ODLedger
import O1Cells

/-! Attach the proofs needed by the concrete receiver without reordering
or synthesizing any item. Reader identifiers refer to different queues. -/
namespace Q1.OccurrenceDelivery.Ledger
open Q1.Progress Q1.Progress.Output
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}

def readerRows (cold : v.state 0 = Pair.initial B) (d : D) (r : R) (n : Nat) :
    List (Direct.Row v d n) :=
  (observedItems v d r n).attach.map fun e =>
    ⟨r,e.val,(memObservedItems cold).mp e.property⟩

theorem readerRowsItems (cold : v.state 0 = Pair.initial B) (d : D) (r : R) (n : Nat) :
    (readerRows cold d r n).map (fun x => x.item) = observedItems v d r n := by
  rw [readerRows, List.map_map]
  exact List.attach_map_subtype_val _

theorem memReaderRows (cold : v.state 0 = Pair.initial B) {d : D} {r : R}
    {x : Direct.Row v d n} : x ∈ readerRows cold d r n ↔ x.r = r := by
  constructor
  · intro found
    unfold readerRows at found
    obtain ⟨_,_,eq⟩ := List.mem_map.mp found
    exact (congrArg Direct.Row.r eq).symm
  · intro eq
    cases x with
    | mk q e actual =>
      change q = r at eq
      subst q
      let found : {e // e ∈ observedItems v d r n} :=
        ⟨e,(memObservedItems cold).mpr actual⟩
      unfold readerRows
      exact List.mem_map.mpr ⟨found,List.mem_attach _ found,rfl⟩

theorem readerRowsNodup (cold : v.state 0 = Pair.initial B) (d : D) (r : R) (n : Nat) :
    (readerRows cold d r n).Nodup := by
  have items :
      ((readerRows cold d r n).map (fun x => x.item)).Nodup := by
    rw [readerRowsItems]
    exact observedItemsNodup v d r n
  exact List.Pairwise.of_map (fun x : Direct.Row v d n => x.item)
    (fun _ _ different equal => different (congrArg Direct.Row.item equal)) items

def domainRows (cold : v.state 0 = Pair.initial B) (d : D) (n : Nat) :
    List (Direct.Row v d n) :=
  (List.finRange 8).flatMap fun r => readerRows cold d r n

theorem domainRowsComplete (cold : v.state 0 = Pair.initial B) {d : D}
    (x : Direct.Row v d n) : x ∈ domainRows cold d n :=
  List.mem_flatMap.mpr ⟨x.r,List.mem_finRange _,(memReaderRows cold).mpr rfl⟩

theorem domainRowsNodup (cold : v.state 0 = Pair.initial B) (d : D) (n : Nat) :
    (domainRows cold d n).Nodup := by
  unfold List.Nodup domainRows
  apply List.pairwise_flatMap.mpr
  refine ⟨fun r _ => readerRowsNodup cold d r n,?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_finRange 8)
  intro r r' different x hx y hy equal
  have left := (memReaderRows cold).mp hx
  have right := (memReaderRows cold).mp hy
  exact different (left.symm.trans ((congrArg Direct.Row.r equal).trans right))

#assert_proof_axioms readerRowsItems
#assert_proof_axioms readerRowsNodup
#assert_proof_axioms domainRowsComplete
#assert_proof_axioms domainRowsNodup
end Q1.OccurrenceDelivery.Ledger
