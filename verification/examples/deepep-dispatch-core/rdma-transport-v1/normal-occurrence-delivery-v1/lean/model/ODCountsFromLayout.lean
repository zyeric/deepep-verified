import ODLayoutNotify
import ODLayoutPrefix
import ODHeadSnapshots
import ODPeerCapacity

/-!
Relate the observed cumulative prefix to the rank-ordered notify loop.
No receiver, issued token table, packet or returned word is produced by
the source computation. All eight peers are needed for a global bound.
-/
namespace Q1.Progress.Output.ReceiveKey
open Q1.OccurrenceDelivery (Batch Src)
open Q1.OccurrenceDelivery.LayoutSource
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000

def SamePrefix (p : Q1.OccurrenceDelivery.Physical.Prefix) (f : Budget.Count) :=
  ∀ n, n ≤ 16 → p.before n = Budget.loop f n

theorem diff {p : Q1.OccurrenceDelivery.Physical.Prefix} {f : Budget.Count}
    (bound : SamePrefix p f) (s : Src) (g : Fin 8) :
    p.count (8*s.val + g.val) = f s g := by
  have lt : 8*s.val + g.val < 16 := Budget.rank_bound s g
  unfold Q1.OccurrenceDelivery.Physical.Prefix.count
  rw [bound _ lt,bound _ (Nat.le_of_lt lt),Budget.loop_eq f _ lt,
    Budget.loop_eq f _ (Nat.le_of_lt lt),Budget.prior_count]

variable {bs : Budget.World} {total : Nat} {raw : Flat.Raw} {B : Launch}
    {g : Fin 8} {d : D} {r : R} {p : Q1.OccurrenceDelivery.Physical.Prefix}

theorem flatCount (cons : Channel.Consumes (bs g) raw total B)
    (s : Src) (d : D) (r : R) :
    (sourceKeys B d r s).length = Budget.rows bs (total/16) d r s g := by
  rw [splitSource,List.length_append,Output.length,Output.length,Channel.readers cons]
  exact (Flat.counters cons.ids total s d r 0).1

theorem countsOfFlat (cons : Channel.Consumes (bs g) raw total B)
    (same : SamePrefix p (Budget.rows bs (total/16) d r)) :
    Counts p g B d r := by
  have first := diff same 0 g
  simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add] at first
  exact ⟨first.trans (flatCount cons 0 d r).symm,
    (diff same 1 g).trans (flatCount cons 1 d r).symm⟩

theorem allRows {raws : Fin 8 → Flat.Raw} {launch : Fin 8 → Launch}
    (cons : ∀ peer, Channel.Consumes (bs peer) (raws peer) total (launch peer))
    (same : SamePrefix p (Budget.rows bs (total/16) d r))
    (fits : ∀ peer, (keys (launch peer) d r).length * 96 < 2^32) :
    p.before 16 ≤ 357913936 ∧ Q1.OccurrenceDelivery.Physical.PrefixInt (p.before 16) :=
  p.ofTables (fun a s => sourceKeys (launch a) d r s) (fun a => countsOfFlat (cons a) same) fits

theorem fromNotify (cons : Channel.Consumes (bs g) raw total B)
    (split : Channel.Split B) (s : Src) (c : D)
    {snap : Snapshot}
    (first : snap.first = Channel.first ((bs g).length s) c)
    (count : snap.tokens = Channel.stop ((bs g).length s) c - Channel.first ((bs g).length s) c)
    (tickets : snap.tickets = Notify.domain (bs g) raw total s c d) :
    (snap.asColumns d r).Shape (B.slice c) d s := by
  have a := Channel.ranges split s c
  rw [cons.sizes] at a
  exact ⟨first.trans a.1.symm,count.trans a.2.symm,
    tickets.trans (Notify.domain_eq cons split s c d)⟩

#assert_proof_axioms diff
#assert_proof_axioms flatCount
#assert_proof_axioms countsOfFlat
#assert_proof_axioms allRows
#assert_proof_axioms fromNotify
end Q1.Progress.Output.ReceiveKey
