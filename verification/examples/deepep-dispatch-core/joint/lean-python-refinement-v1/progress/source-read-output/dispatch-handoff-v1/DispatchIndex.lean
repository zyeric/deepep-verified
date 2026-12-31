import DispatchRows
import CombineIndex

namespace N9.Handoff
open JointReceiver
open N9.ReceiverClosure N9.Reference N9.Batching
open JointSender.Composition

abbrev rankOf := Fixture.destinationRank

def wanted (dst : Fin 2) (r : Fin 8) := (Fixture.config dst r).wanted

def lookup (dst : Fin 2) (r : Fin 8) (src : Fin 2) (t : Fin 9) :=
  NormalCombine.reverseRow (Fixture.routes src dst) r.val
    (Fixture.cudaInitialBase dst r src) t.val

-- Enumerate output addresses by the semantic token identity. This
-- uses neither compact ordinal from dispatch's two handoff tables.
def addresses (xs : List Image) (src : Fin 2) (t : Fin 9) :=
  xs.zipIdx.filterMap fun e =>
    if e.1.source = src ∧ e.1.token = t.val then some e.2 else none

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem inverse (dst : Fin 2) (r : Fin 8) (src : Fin 2) (t : Fin 9) :
    addresses (orderedOutput (wanted dst r)) src t = (lookup dst r src t).toList := by
  decide +revert +kernel

theorem lookup_iff {dst : Fin 2} {r : Fin 8} {src : Fin 2} {t : Fin 9} {pos : Nat} :
    lookup dst r src t = some pos ↔
    ∃ img, (orderedOutput (wanted dst r))[pos]? = some img ∧
      img.source = src ∧ img.token = t.val := by
  rw [← Option.mem_toList,← inverse,addresses,List.mem_filterMap]
  constructor
  · rintro ⟨⟨img,i⟩,mem,h⟩
    simp only at h
    split at h
    · rename_i good
      cases h
      exact ⟨img,List.mem_zipIdx_iff_getElem?.mp mem,good⟩
    · contradiction
  · rintro ⟨img,atPos,good⟩
    exact ⟨(img,pos),List.mem_zipIdx_iff_getElem?.mpr atPos,by simp [good.1,good.2]⟩

theorem validImage {dst : Fin 2} {r : Fin 8} {pos : Nat} {img : Image}
    (inOut : (orderedOutput (wanted dst r))[pos]? = some img) :
    img.token < 9 ∧ img.mask = Fixture.tokenMask img.source dst img.token ∧
    img.mask.testBit r.val = true := by
  have candidates := List.mem_append.mp (List.mem_of_getElem? inOut)
  have any (s : Fin 2) (m : img ∈ wanted dst r s) :
      img.token < 9 ∧ img.mask = Fixture.tokenMask img.source dst img.token ∧
      img.mask.testBit r.val = true := by
    obtain ⟨found,keep⟩ := List.mem_filter.mp m
    have mem : img ∈ Fixture.routedRecords s dst := by
      rcases source_cases s with rfl | rfl <;> simpa [Fixture.config,Inputs.stream] using found
    obtain ⟨⟨token,i⟩,inside,eq⟩ := List.mem_map.mp mem
    have h := List.mem_zipIdx_iff_getElem?.mp inside
    have bound := List.mem_range.mp (List.mem_filter.mp (List.mem_of_getElem? h)).1
    subst img
    exact ⟨bound,rfl,keep⟩
  exact candidates.elim (any 0) (any 1)

-- All reachable states of the packing + RDMA delivery + credit system,
-- not a selected favorable trace, supply the per-source ordering.
def selected (s : State) (dst : Fin 2) (r : Fin 8) :=
  (s.delivery.joint.lanes dst r).forwarder.selection.records

abbrev Reached (s : State) := CommVerify.Reachable State.Transition initial s

theorem ordered {s : State} (reach : Reached s) (dst : Fin 2) (r : Fin 8) :
    SourcesPrefix (selected s dst r) (wanted dst r) :=
  Selector.sources_prefix
    (((State.reachable_sound reach).1.delivery.joint.lanes dst r).forwarder.selector)

theorem drained {s : State} (reach : Reached s) {dst : Fin 2} {r : Fin 8}
    (retired : (s.delivery.joint.lanes dst r).forwarder.retired = true) :
    (selected s dst r).length = (orderedOutput (wanted dst r)).length := by
  have h := ((State.reachable_sound reach).1.delivery.joint.lanes dst r).forwarder
  have complete (i : Fin 2) : fromSource i (selected s dst r) = wanted dst r i := by
    have off := h.retiredDone retired i
    have size : ((Fixture.config dst r).stream i).length ≤
        (s.delivery.joint.lanes dst r).forwarder.selection.scanned i := by
      unfold Selector.scanned
      omega
    unfold selected
    rw [h.selector.bySource,List.take_of_length_le size]
    rfl
  rw [← source_count,complete,complete,orderedOutput,List.length_append]

#assert_proof_axioms lookup_iff
#assert_proof_axioms validImage
#assert_proof_axioms ordered
#assert_proof_axioms drained
end N9.Handoff
