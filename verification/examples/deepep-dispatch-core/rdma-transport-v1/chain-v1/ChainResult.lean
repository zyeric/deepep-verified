import ChainJoin
import ChainPhase
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

namespace Channel
variable (a : Channel)

structure Joint (h : a.Valid) (ch : D) (p : a.Packing) where
  flow : a.Flow ch p
  v : ∀ r, Q.Values (a.queue r)
  e : ∀ r, (a.queue r).Ex
  ready : ∀ r, flow.Ready h r (v r) (e r)

variable {a} {ch : D} {p : a.Packing} {h : a.Valid}

namespace Joint
variable (z : a.Joint h ch p)

theorem path (r : Reader) (s : D) (i : a.T s) :
    let test := (unpack (z.flow.read r false s i) .mask).testBit r.val
    (test = true ↔ ∃ j : (a.queue r).I, a.selectedAt r j=(s,i.val) ∧
        ∀ k, a.selectedAt r k=(s,i.val) → k=j) ∧
    (∃ b ∈ (a.path r).log, b.s=s ∧ b.lo ≤ i.val ∧ i.val < b.hi ∧
      (a.rx r s i).upper=b.upper ∧ (a.rx r s i).report=(a.rx r s b.lo).report) ∧
    ∀ j : a.T s, i.val < j.val → a.slot s i = a.slot s j →
      (a.rx r s i).inspect < (a.tx s j).admit ∧
      (test = true → ∀ b, z.flow.c.serve r s i b < (a.tx s j).admit) := by
  refine ⟨z.flow.branch h r s i,Valid.exact a h r s i,?_⟩
  intro j lt same
  rw [z.flow.mask h]
  have edges := fun b => (z.flow.timed r).reuse s i j b h lt same
  exact ⟨(edges 0).1,fun hit b => (edges b).2 hit⟩

theorem grants (s : D) :
    ∃ gs, a.copied s gs ∧ ∀ g ∈ gs, ∀ r, ∀ i : a.T s, i.val < g.1 →
      (a.rx r s i).inspect < g.2 ∧
      ((unpack (z.flow.read r false s i) .mask).testBit r.val = true →
        ∀ b, z.flow.c.serve r s i b < g.2) := by
  obtain ⟨gs,ok,paid⟩ := h.guarded s
  refine ⟨gs,ok,?_⟩
  intro g mem r i old
  have time := paid g mem r i old
  rw [z.flow.mask h]
  exact ⟨Nat.lt_trans (h.window s r i).2.2 time,
    fun hit b => Nat.lt_trans ((z.flow.timed r).before s i b h hit) time⟩

theorem result (r : Reader) (s : D) (t : Nat) :
    t ∈ selected a.p r s ↔ Q.Correct (p.input r) (a.path r).out.record.p (z.e r) s t :=
  z.flow.output h (z.ready r) s t

theorem existsFor (h : a.Valid) (ch : D) (p : a.Packing) (space : ∀ r, a.spacing r)
    (prior : D → Nat → Nat) (init : Reader → Q.Cell → Nat) :
    ∃ z : a.Joint h ch p, z.flow = Flow.witness h ch p space prior ∧
      (∀ r, (z.v r).initial = init r) ∧ ∀ r s t,
        t ∈ selected a.p r s ↔ Q.Correct (p.input r) (a.path r).out.record.p (z.e r) s t := by
  let g := Flow.witness h ch p space prior
  have runs : ∀ r, ∃ v : Q.Values (a.queue r), v.initial=init r ∧
      ∃ e, g.Ready h r v e := by
    intro r
    have check := (h.route r).sample
    obtain ⟨v,start,e,x⟩ := Q.Tma.Edges.witness (Q.Record.valid check.1) check.2.2
      (p.input r) (p.legal r) (init r)
    exact ⟨v,start,e,(g.reduce h _ _ _).mpr x⟩
  let v := fun r => Classical.choose (runs r)
  let ev := fun r => (Classical.choose_spec (runs r)).2
  let x : a.Joint h ch p := ⟨g,v,fun r => Classical.choose (ev r),fun r => Classical.choose_spec (ev r)⟩
  exact ⟨x,rfl,fun r => (Classical.choose_spec (runs r)).1,x.result⟩
end Joint

def Certified (a : Channel) (ch : D) :=
  ∃ h : a.Valid, Nonempty a.Packing ∧
    (∀ p : a.Packing, ∀ init : Reader → Q.Cell → Nat, ∃ z : a.Joint h ch p, ∀ r, (z.v r).initial = init r) ∧
    ∀ p (z : a.Joint h ch p) r s t,
      t ∈ selected a.p r s ↔ Q.Correct (p.input r) (a.path r).out.record.p (z.e r) s t

theorem certified (h : a.Valid) (ok : a.packable) (space : ∀ r, a.spacing r) (ch : D) :
    a.Certified ch := by
  refine ⟨h,Packing.nonempty h ok,?_,fun _ z => z.result⟩
  intro p init
  obtain ⟨z,_,start,_⟩ := Joint.existsFor h ch p space (fun _ _ => 0) init
  exact ⟨z,start⟩

#assert_proof_axioms Joint.path
#assert_proof_axioms Joint.grants
#assert_proof_axioms Joint.existsFor
#assert_proof_axioms certified
end Channel
end CommVerify.DeepEP.Normal.Chain
