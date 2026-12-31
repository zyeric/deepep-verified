import ChainTmaLocal
import ChainCuts
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain.Channel

-- Raw measured columns 0..7 in NVL ticket order. Keep natural numbers
-- even for source and parity so out-of-range observations cannot wrap.
structure Hit where
  source : Nat
  rdmaTicket : Nat
  fwdPhase : Nat
  fwdNext : Nat
  rxPhase : Nat
  rxNext : Nat
  rxUpper : Nat
  nvlCredit : Nat
  deriving Inhabited

abbrev Hits := Reader → List Hit
variable (a : Channel) (m : Hits)

def rowAt (r : Reader) (j : (a.queue r).I) := (m r)[j.val]?.getD default

def phases :=
  ∀ r : Reader, (m r).length = (a.queue r).n ∧
    ∀ j : (a.queue r).I, let x := a.rowAt m r j
      x.source = (a.selectedAt r j).1.val ∧ x.rdmaTicket = (a.selectedAt r j).2 ∧
      x.fwdPhase = j.val%2 ∧ x.fwdNext = 1-j.val%2 ∧
      x.rxPhase = j.val%2 ∧ x.rxNext = 1-j.val%2 ∧
      x.rxUpper = (a.queue r).batch j ∧
      ∀ k : (a.queue r).Scan, (a.queue r).contains k j →
        x.nvlCredit = (a.path r).out.credit.used k.val

instance : Decidable (a.phases m) := by
  unfold phases Q.contains
  dsimp only
  infer_instance

-- A parity observation alone cannot identify the completed transaction.
-- In any pair of good ledgers, use the ordinal of the unique selected
-- ticket to relate the measured bits to all lanes of both warps.
def Matches :=
  ∀ r : Reader, (m r).length = (a.queue r).n ∧
    ∀ (tx : Q.Tma.Trace (a.queue r) 1584) (rx : Q.Tma.Trace (a.queue r) 1536),
      tx.Good → rx.Good →
      ∀ j : (a.queue r).I, ∃ x : Hit, (m r)[j.val]? = some x ∧
        x.source = (a.selectedAt r j).1.val ∧ x.rdmaTicket = (a.selectedAt r j).2 ∧
        x.rxUpper = (a.queue r).batch j ∧
        (∃ k : (a.queue r).Scan, (a.queue r).contains k j ∧
          x.nvlCredit = (a.path r).out.credit.used k.val ∧
          (a.path r).out.credit.observed[k.val]? = some (x.nvlCredit+1)) ∧
        (tx.incoming j).ordinal = j.val ∧ (tx.outgoing j).copy.ordinal = j.val ∧
        (rx.incoming j).ordinal = j.val ∧ (rx.outgoing j).copy.ordinal = j.val ∧
        ∀ l, tx.observed l j = j.val ∧ rx.observed l j = j.val ∧
          x.fwdPhase = tx.parity l j.val ∧ x.fwdNext = tx.parity l (j.val+1) ∧
          x.rxPhase = rx.parity l j.val ∧ x.rxNext = rx.parity l (j.val+1)

theorem matching (v : a.Valid) (ok : a.phases m) : a.Matches m := by
  intro r
  obtain ⟨len,rows⟩ := ok r
  refine ⟨len,?_⟩
  intro tx rx t u j
  obtain ⟨s,i,p,q,w,z,e,c⟩ := rows j
  obtain ⟨t₁,_,t₂,_⟩ := t.generation j 0
  obtain ⟨u₁,_,u₂,_⟩ := u.generation j 0
  refine ⟨a.rowAt m r j,?_,s,i,e,?_,t₁,t₂,u₁,u₂,?_⟩
  · have lt : j.val < (m r).length := len.symm ▸ j.isLt
    simp [rowAt,List.getElem?_eq_getElem lt]
  · have check := (v.route r).sample
    obtain ⟨k,h⟩ := (Q.Record.valid check.1).fromScan j
    refine ⟨k,h,c k h,?_⟩
    have ⟨_,_,_,_,_,_,_,obs⟩ := check.2.2.2.2.2 k
    have ne : (a.queue r).beginAt k ≠ (a.queue r).top k := Nat.ne_of_lt (Nat.lt_of_le_of_lt h.1 h.2)
    rw [c k h]
    exact obs.trans (by rw [ite_eq_right ne])
  · intro l
    obtain ⟨_,f,_,fp,fq⟩ := t.generation j l
    obtain ⟨_,g,_,gp,gq⟩ := u.generation j l
    exact ⟨f,g,p.trans fp.symm,q.trans fq.symm,w.trans gp.symm,z.trans gq.symm⟩

#assert_proof_axioms matching
end CommVerify.DeepEP.Normal.Chain.Channel
