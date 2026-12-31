import ODChannelPlacement

/-! The total number of output rows may include every sending NVL peer.
The per-peer hypothesis below is deliberately universal. -/
namespace Q1.OccurrenceDelivery.Physical
set_option maxHeartbeats 2500000

def Prefix.localRows (p : Prefix) (g : Fin 8) : Nat := (p.atPeer g).total

theorem Prefix.account (p : Prefix) :
    p.before 16 = p.localRows 0 + p.localRows 1 + p.localRows 2 + p.localRows 3 +
      p.localRows 4 + p.localRows 5 + p.localRows 6 + p.localRows 7 := by
  have h (g : Fin 8) :
      p.localRows g + p.before g.val + p.before (8+g.val) =
      p.before (g.val+1) + p.before (8+g.val+1) := by
    have x := p.monotone g.val (g.val+1) (by omega) (by omega)
    have y := p.monotone (8+g.val) (8+g.val+1) (by omega) (by omega)
    unfold localRows Segments.total atPeer count
    dsimp only
    omega
  have start := p.start
  have a0 : p.localRows 0 + p.before 0 + p.before 8 = p.before 1 + p.before 9 := h 0
  have a1 : p.localRows 1 + p.before 1 + p.before 9 = p.before 2 + p.before 10 := h 1
  have a2 : p.localRows 2 + p.before 2 + p.before 10 = p.before 3 + p.before 11 := h 2
  have a3 : p.localRows 3 + p.before 3 + p.before 11 = p.before 4 + p.before 12 := h 3
  have a4 : p.localRows 4 + p.before 4 + p.before 12 = p.before 5 + p.before 13 := h 4
  have a5 : p.localRows 5 + p.before 5 + p.before 13 = p.before 6 + p.before 14 := h 5
  have a6 : p.localRows 6 + p.before 6 + p.before 14 = p.before 7 + p.before 15 := h 6
  have a7 : p.localRows 7 + p.before 7 + p.before 15 = p.before 8 + p.before 16 := h 7
  omega

theorem Prefix.totalBound (p : Prefix) (bound : ∀ g, p.localRows g * 96 < 2^32) :
    p.before 16 ≤ 357913936 ∧ PrefixInt (p.before 16) := by
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  have b4 := bound 4
  have b5 := bound 5
  have b6 := bound 6
  have b7 := bound 7
  rw [prefixInt_iff]
  have total := p.account
  omega

/-- Only after adding the other seven peers do the per-peer bounds
control the complete allocation. -/
theorem Prefix.ofTables (p : Prefix) (keys : Fin 8 → Src → List Tok)
    (sizes : ∀ g, Across p g (keys g 0) (keys g 1))
    (bound : ∀ g, (keys g 0 ++ keys g 1).length * 96 < 2^32) :
    p.before 16 ≤ 357913936 ∧ PrefixInt (p.before 16) := by
  apply p.totalBound
  intro g
  have b := bound g
  rw [List.length_append] at b
  simp only [localRows,Segments.total,atPeer,(sizes g).1,(sizes g).2]
  exact b

end Q1.OccurrenceDelivery.Physical
