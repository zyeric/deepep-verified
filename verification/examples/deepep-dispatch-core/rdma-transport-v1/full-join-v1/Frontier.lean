import Witness

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
open CommVerify.EventGraph Prehead

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
  {m : Group} {xs : List Entry} {ops : Entry → Prehead.Scan}
  (f : Forward m p e) (t : Return m xs p e) (s : Shared p e f t ops)

-- Independent forward-direction premise on the *current* ticket.
-- Use an equal-size metadata projection with a specific reads-from,
-- or establish the necessary arrival order from the forward tail.
def Arrived (j : Nat) (r : Peer) :=
  let u := f.atPC r 0 (4*j+2)
  e.readsFrom u = t.replace j ∨ e.cause (t.replace j) u

-- A retirement scan is valid, but cannot authorize any ticket of
-- this stream. Even an active operand greater than j is impossible.
include s in
theorem frontier (h : Consistent p e) (small : Bounded xs)
    (valid : Reached m.count xs ops f.offers) (folded : Minimum m.count xs ops)
    {x : Entry} (hx : x ∈ xs) (a r : Peer) (j : Fin (m.rows a).length)
    (sample : (m.rows a)[j].head = x.2.1) (size : j.val < m.count)
    (current : Arrived f t j.val r) :
    ∃ k, ops x r = some k ∧ x.2.1 ≤ k ∧ k ≤ j.val := by
  let d := mapping f t s h small
  have join : Joins d := f.join d rfl rfl valid
  have pub : Published d := fun y hy i =>
    ⟨s.release i _ (valid y hy i), (s.reads y hy i).2.2.2.1, s.cta y hy i⟩
  have upper : (ops x r).getD m.count ≤ j.val := by
    apply Nat.le_of_not_gt
    intro exceeds
    have read := f.maskRead r j.val size
    have rf := (observed d folded h hx r (small x hx).1).2
    obtain ⟨arrive,depart,left,middle,right⟩ := join.ordered x hx r j.val
      (f.atPC r 0 (4*j.val+2)) (Or.inl ⟨size,rfl⟩) exceeds
    obtain ⟨rel,acq,scope⟩ := pub x hx r
    have back := h.causeTrans
      (h.handoff (d.read x hx r) rf rel acq scope right (d.scanned x hx r))
      (t.link h small x hx a j sample).1
    have ordered : e.cause arrive (t.replace j.val) := by
      rcases middle with rfl | edge
      · exact back
      · exact h.causeTrans edge back
    have path := h.causeTrans (h.programOrderCausal left) ordered
    rcases current with rf | edge
    · exact h.noFutureSource read path rf
    · exact h.causeIrrefl _ (h.causeTrans path edge)
  have lowerBound : x.2.1 ≤ (ops x r).getD m.count :=
    (folded x hx).1 ▸ lower (List.mem_ofFn.mpr ⟨r,rfl⟩)
  cases hoper : ops x r with
  | none => simp [hoper] at upper; omega
  | some k => exact ⟨k,rfl,by simpa [hoper] using lowerBound,by simpa [hoper] using upper⟩

#assert_proof_axioms frontier

namespace Witness
theorem usesActive (r : Peer) :
    ∃ k, decision sample r = some k ∧ 2 ≤ k ∧ k ≤ 4 := by
  have fit : Fits heads reportList rows := by decide +kernel
  have same : forward.offers = peerRanges rows := by
    funext i
    have js : ∀ i : Peer, rows[i.val]? = some [[true,false],[false,false,false]] := by decide +kernel
    simp [peerRanges,js,forward,bits]
  apply frontier forward ret shared ok fit.1 (by rw [same]; exact fit.2.2.1)
    fit.2.1 (x := sample) (by decide) 0 r ⟨4,by decide⟩ rfl (by decide)
  right
  change 2514 < 256*18+8*0+r.val+100
  omega

#assert_proof_axioms usesActive
end Witness
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
