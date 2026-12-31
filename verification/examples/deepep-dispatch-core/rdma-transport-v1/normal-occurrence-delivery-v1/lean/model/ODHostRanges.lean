import ODHostSamples

/-! The model's mask uses natural-number intervals. Show which signed
observer results those intervals allow on a consumed row. -/
namespace Q1.OccurrenceDelivery.HostSample
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal (K)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem asNatural (lo width i bits : Nat) (legal : Nvl.Pack.admissible i)
    (small : lo + width < 2147483648) :
    Nvl.Pack.spec lo width (Nvl.Pack.signed i) bits =
      if lo ≤ i ∧ i < lo + width then ((↑(i-lo) : Int), bits) else (-1, 0) := by
  unfold Nvl.Pack.admissible Nvl.Pack.invalid at legal
  unfold Nvl.Pack.spec Nvl.Pack.signed
  (repeat' split) <;> first | rfl | omega | (apply Prod.ext <;> simp <;> omega)

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Q1.Progress.Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Entrance.Supplied u fit h done) (d : D) (x : Direct.Row v d n)

theorem naturalFields (k : K) (small : u.lo d x.r + u.experts d x.r < 2147483648) :
    let raw := u.data x.item.source (x.item.key B).2
    let i := raw (1544+k.val)
    (Nvl.Pack.signed (readIdx q d x k), readWeight q d x k) =
      if u.lo d x.r ≤ i ∧ i < u.lo d x.r + u.experts d x.r then
        ((↑(i-u.lo d x.r) : Int), raw (1548+k.val))
      else (-1, 0) :=
  (fields q d x k small).trans (asNatural _ _ _ _
    (u.top _ _ x.actual.eligible.1 k.val k.isLt).1 small)

private theorem fstTest (valid : Prop) [Decidable valid] (i bits : Nat) :
    0 ≤ (if valid then ((↑i : Int), bits) else (-1, 0)).1 ↔ valid := by
  by_cases hit : valid
  · simp [hit]
  simp [hit]

theorem active_iff (k : K) (small : u.lo d x.r + u.experts d x.r < 2147483648) :
    0 ≤ Nvl.Pack.signed (readIdx q d x k) ↔
      u.lo d x.r ≤ u.data x.item.source (x.item.key B).2 (1544+k.val) ∧
      u.data x.item.source (x.item.key B).2 (1544+k.val) < u.lo d x.r + u.experts d x.r := by
  have eq := congrArg Prod.fst (naturalFields q d x k small)
  exact (iff_of_eq (congrArg (fun j : Int => (0 : Int) ≤ j) eq)).trans (fstTest _ _ _)

theorem someActive (routed : u.Routed) (small : u.lo d x.r + u.experts d x.r < 2147483648) :
    ∃ k : K, 0 ≤ Nvl.Pack.signed (readIdx q d x k) := by
  obtain ⟨k,hit⟩ := (routed x.item.source (x.item.key B).2 x.actual.eligible.1 d x.r).mp
    x.actual.eligible.2
  exact ⟨k,(active_iff q d x k small).mpr hit⟩

#assert_proof_axioms asNatural
#assert_proof_axioms naturalFields
#assert_proof_axioms active_iff
#assert_proof_axioms someActive
end
end Q1.OccurrenceDelivery.HostSample
