import ChainResult
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

namespace Channel
variable (a : Channel)

-- Consecutive source tickets with the same publication cut form one
-- transport chunk. A cached tail must still select an entire prefix.
def postedEnd (s : D) (u : Nat) :=
  0 < u ∧ u ≤ a.n s ∧ (u < a.n s →
    (a.tx s (u-1)).posted < (a.tx s u).posted)
instance (s : D) (u : Nat) : Decidable (a.postedEnd s u) := by unfold postedEnd;infer_instance

def offers :=
  ∀ r : Reader, ∀ b ∈ (a.path r).log,
    a.postedEnd b.s b.upper ∧ b.upper ≤ b.lo+a.capacity
instance : Decidable a.offers := by unfold offers;infer_instance

theorem prefixSeen (h : a.Valid) (ok : a.offers) (r : Reader) (s : D) (i j : a.T s) :
    let u := (a.rx r s i).upper
    j.val < u ↔ (a.tx s j).posted ≤ (a.tx s (u-1)).posted := by
  obtain ⟨b,hb,src,_,_,eq,_⟩ := Valid.exact a h r s i
  have ends := (ok r b hb).1
  rw [src,← eq] at ends
  obtain ⟨lo,hi,next⟩ := ends
  dsimp only
  constructor
  · intro lt;exact h.monotone s _ _ (by omega) (by omega)
  · intro le
    by_cases lt : j.val < (a.rx r s i).upper
    · exact lt
    have k := h.monotone s (a.rx r s i).upper j (by omega) j.isLt
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans k le) (next (by omega)))

theorem seenBeforeRead {ch : D} {p : a.Packing} {h : a.Valid} (z : a.Joint h ch p)
    (ok : a.offers) (r : Reader) (s : D) (i j : a.T s)
    (offered : j.val < (a.rx r s i).upper) (b : ByteIx) (data : Bool)
    (act : a.needed r s i b data) :
    let g := z.flow.graph s
    g.arrival (g.put j b) ≤ (g.view r data i b).validated := by
  have read := (z.flow.look s).read r data i b act
  exact Nat.le_trans ((z.flow.land s).arrives j b)
    (Nat.le_trans ((a.prefixSeen h ok r s i j).mp offered)
      (Nat.le_trans ((z.flow.look s).offered r data i b act)
        (CommVerify.ProxySnapshot.Lookup.sufficient read.valid read.fresh)))

#assert_proof_axioms prefixSeen
#assert_proof_axioms seenBeforeRead
end Channel
end CommVerify.DeepEP.Normal.Chain
