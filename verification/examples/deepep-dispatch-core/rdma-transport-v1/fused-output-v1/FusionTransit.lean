import FusionTiles
import LedgerBind
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

def Plan.resumePC (t : Plan) (s : Fin 2) (_ : Peer) (_ : Lane) (i : Nat) :=
  t.readyAt false (t.pos s (i/4))

def column (b : Fin (Device.width false)) : Col :=
  ⟨b.val/4,by have h : b.val < 1584 := b.isLt;omega⟩

namespace Plan.Valid
variable {t : Plan} {d : LedgerData} {rs : List Row} (h : t.Valid d rs)
include h

theorem producer (j : Nat) (hj : j < 128) :
    Four.producer (rs[j]'(by have := h.ledger.size;omega)) = t.owner j := by
  apply Fin.ext
  change _ % 2 = _
  rw [(h.identity j hj).2.2.1,Nat.mod_eq_of_lt (Fin.isLt _)]

theorem job (r : Peer) (j : Nat) (hg : j < (jobs d.measured r).length) :
    r = 7 ∧ j < 128 ∧ (jobs d.measured r)[j] = (t.owner j,t.q j) := by
  by_cases e : r = 7
  · subst r
    have hj : j < 128 := h.ledger.whole ▸ hg
    refine ⟨rfl,hj,?_⟩
    rw [h.ledger.pick j (by have := h.ledger.size;omega) hg,h.producer j hj,
      (h.identity j hj).2.2.2.1]
  · have sz := h.ledger.empty r e
    have bad : (jobs d.measured r).length = 0 := by rw [sz];rfl
    omega

noncomputable def transfers (slots : List Nat) :
    Device.Transfers (t.run slots) t.resumePC d.measured false where
  service s _ q b := t.fetch s q (column b)
  tx _ := t.notifyAt false
  early _ _ := false
  notify := by
    intro r g b
    obtain ⟨_,hj,eq⟩ := h.job r g.val g.isLt
    simp only [Fin.getElem_fin,eq]
    change t.f (t.pos (t.owner g.val) (t.q g.val))+12 < t.f g.val+30
    rw [(h.identity _ hj).2.1];omega
  resume := by
    intro r g
    obtain ⟨_,hj,eq⟩ := h.job r g.val g.isLt
    simp only [Fin.getElem_fin,eq]
    change t.f g.val+30 < t.f (t.pos (t.owner g.val) ((4*t.q g.val+3)/4))+40
    rw [show (4*t.q g.val+3)/4 = t.q g.val by omega,(h.identity _ hj).2.1];omega

noncomputable def phases (slots : List Nat) :=
  Device.build h.ledger.pair (h.transfers slots)

theorem generation (slots : List Nat) (j : Nat) (hj : j < 128) :
    (h.phases slots).generation (t.owner j) 7 (t.q j) = j ∧
    (h.phases slots).observed (t.owner j) 7 (t.q j) = j := by
  have hg : j < (jobs d.measured 7).length := by rw [h.ledger.whole];exact hj
  have a := (h.phases slots).indexed 7 ⟨j,hg⟩
  have e : (h.phases slots).jobs 7 = jobs d.measured 7 := rfl
  simp only [Fin.getElem_fin,e,(h.job 7 j hg).2.2] at a
  exact a

theorem relay (slots : List Nat) (a : Part) (j : Nat) (hj : j < 128) :
    Exact (t.program slots) (t.run slots) (t.take a j) (.write a.shared j) ∧
    (t.program slots).writeValue (.write a.out j) = (t.run slots).readValue (t.service a j) ∧
    (t.run slots).cause (.write a.out j) (t.waitAt a.rx j) := by
  have ok := h.consistent slots
  apply (t.tile slots ok a).relay ok _ j hj
  intro i _
  change t.beginAt a.rx i + 30 < t.beginAt a.rx i + 40
  omega

#assert_proof_axioms generation
#assert_proof_axioms relay
end Plan.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
