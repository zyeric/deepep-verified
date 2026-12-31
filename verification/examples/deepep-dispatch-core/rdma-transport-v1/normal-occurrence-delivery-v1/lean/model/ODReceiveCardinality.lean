import ODCountsFromLayout

/-! A receive cardinality for one physical source peer. Two rank
segments suffice. Full-array alignment is needed by neither proof. -/
namespace Q1.Progress.Output.ReceiveKey
open Q1.Progress
open Q1.OccurrenceDelivery (Src)
open Q1.OccurrenceDelivery.LayoutSource
set_option maxRecDepth 65536

theorem peerTotalOfCounts {p : Q1.OccurrenceDelivery.Physical.Prefix} {g : Fin 8} {B : Launch} {d : D} {r : R}
    (sizes : Counts p g B d r) :
    (p.atPeer g).total = (keys B d r).length := by
  change p.count g.val + p.count (8+g.val) = _
  rw [sizes.1,sizes.2,keys,List.length_append]

/-- Only the two before/after boundary pairs for physical ranks g and
8+g are needed. The caller still supplies their observation identity. -/
def PeerPrefix (p : Q1.OccurrenceDelivery.Physical.Prefix) (f : Budget.Count) (g : Fin 8) : Prop :=
  ∀ s : Src,
    p.before (Budget.rank s g) = Budget.loop f (Budget.rank s g) ∧
    p.before (Budget.rank s g+1) = Budget.loop f (Budget.rank s g+1)

theorem peerPrefixOfFull {p : Q1.OccurrenceDelivery.Physical.Prefix} {f : Budget.Count} {g : Fin 8}
    (whole : SamePrefix p f) : PeerPrefix p f g := by
  intro s
  have lt := Budget.rank_bound s g
  exact ⟨whole _ (Nat.le_of_lt lt),whole _ lt⟩

theorem countOfPeerPrefix {p : Q1.OccurrenceDelivery.Physical.Prefix} {f : Budget.Count} {g : Fin 8}
    (observed : PeerPrefix p f g) (s : Src) :
    p.count (Budget.rank s g) = f s g := by
  have lt := Budget.rank_bound s g
  unfold Q1.OccurrenceDelivery.Physical.Prefix.count
  rw [(observed s).2,(observed s).1,
    Budget.loop_eq f (Budget.rank s g+1) lt,
    Budget.loop_eq f (Budget.rank s g) (Nat.le_of_lt lt)]
  exact Budget.prior_count f s g

theorem countsOfPeerPrefix {p : Q1.OccurrenceDelivery.Physical.Prefix} {bs : Budget.World} {g : Fin 8}
    {B : Launch} {raw : Flat.Raw} {total : Nat} {d : D} {r : R}
    (cons : Channel.Consumes (bs g) raw total B)
    (observed : PeerPrefix p (Budget.rows bs (total/16) d r) g) :
    Counts p g B d r := by
  have first := (countOfPeerPrefix observed 0).trans (flatCount cons 0 d r).symm
  have second := (countOfPeerPrefix observed 1).trans (flatCount cons 1 d r).symm
  simp only [Budget.rank,Fin.val_zero,Nat.mul_zero,Nat.zero_add] at first
  exact ⟨first,second⟩

theorem peerTotalOfFullPrefix {p : Q1.OccurrenceDelivery.Physical.Prefix} {bs : Budget.World} {g : Fin 8}
    {B : Launch} {raw : Flat.Raw} {total : Nat} {d : D} {r : R}
    (cons : Channel.Consumes (bs g) raw total B)
    (observed : SamePrefix p (Budget.rows bs (total/16) d r)) :
    (p.atPeer g).total = (keys B d r).length :=
  peerTotalOfCounts (countsOfFlat cons observed)

#assert_proof_axioms peerTotalOfCounts
#assert_proof_axioms peerPrefixOfFull
#assert_proof_axioms countOfPeerPrefix
#assert_proof_axioms countsOfPeerPrefix
#assert_proof_axioms peerTotalOfFullPrefix
end Q1.Progress.Output.ReceiveKey
