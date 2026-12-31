import ParamLocal
import PhaseLedger
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Q.Tma
open CommVerify.Completion
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

-- One Trace is for a single warp, local issuer lane 0 and mbarrier
-- normalized to address 0. The source is global and the staging area is
-- private. The forwarder counts hits across both domains. Misses leave
-- this state unchanged. The receiver counts consumed NVL tickets.
structure Trace (q : Q) (bytes : Nat) where
  state : Nat → Phase.State
  parity : Lane → Nat → Nat
  incoming : q.I → Copy
  serviced : q.I → List (Fin bytes)
  early : q.I → Bool
  observed : Lane → q.I → Nat
  outgoing : q.I → GroupCopy

namespace Trace
variable {q : Q} {bytes : Nat}

-- Single arrival, no foreign completions. Successful inspection for all
-- lanes precedes the next issue (see Pipe). No generation is supplied as
-- an input bound for the parity observation.
structure Good (r : Trace q bytes) : Prop where
  pos : 0 < bytes
  granularity : bytes%16 = 0
  limit : bytes ≤ 1048575
  init : r.state 0 = Phase.clean 0
  zero : ∀ l, r.parity l 0 = 0
  descriptor : ∀ j : q.I, (r.incoming j).owner=0 ∧
    (r.incoming j).barrier = some (r.state j.val).bar.address ∧
    (r.incoming j).ordinal = (r.state j.val).bar.generation ∧ (r.incoming j).bytes = bytes
  success : ∀ j : q.I, Phase.hit bytes (r.serviced j) (r.early j) (r.state j.val)
    = some (r.state (j.val+1))
  acquire : ∀ l, ∀ j : q.I, (r.state (j.val+1)).bar.observe 0 (r.parity l j.val) =
    some (r.observed l j)
  flip : ∀ l, ∀ j : q.I, r.parity l (j.val+1) = 1-r.parity l j.val
  store : ∀ j, (r.outgoing j).copy.ordinal=r.observed 0 j ∧
    (r.outgoing j).copy.source=(r.incoming j).destination ∧ (r.outgoing j).copy.bytes=bytes
  drain : ∀ j, (r.outgoing j).covers 0 .full = true

namespace Good
variable {r : Trace q bytes} (g : r.Good)
include g

theorem atPrefix (i : Nat) (le : i ≤ q.n) :
    r.state i = Phase.clean i ∧ ∀ l, r.parity l i = i%2 := by
  induction i with
  | zero => exact ⟨g.init,g.zero⟩
  | succ i ih =>
    obtain ⟨cl,par⟩ := ih (by omega)
    let j : q.I := ⟨i,le⟩
    have succ := g.success j
    change Phase.hit _ _ _ (r.state i) = some (r.state (i+1)) at succ
    rw [cl] at succ
    refine ⟨(Phase.allServiced succ).2.2,fun l => ?_⟩
    have fl : r.parity l (i+1)=1-r.parity l i := g.flip l j
    rw [fl,par];omega

theorem transaction (j : q.I) :
    (r.serviced j).Nodup ∧ (r.serviced j).length=bytes ∧ (∀ b, b ∈ r.serviced j) ∧
    Phase.charge bytes (r.serviced j) (r.early j) (r.state j.val).bar =
      some ⟨0,j.val,some bytes,bytes⟩ := by
  have init := (g.atPrefix j.val (by omega)).1
  have s := g.success j
  rw [init] at s
  obtain ⟨nd,all,_⟩ := Phase.allServiced s
  have len : (r.serviced j).length=bytes := by
    have one := nd.length_le_of_subset
      (show r.serviced j ⊆ List.finRange bytes from fun b _ => List.mem_finRange b)
    have two := (List.nodup_finRange bytes).length_le_of_subset
      (show List.finRange bytes ⊆ r.serviced j from fun b _ => all b)
    rw [List.length_finRange] at one two
    omega
  refine ⟨nd,len,all,?_⟩
  rw [init,Phase.readyCharge nd,len]

theorem generation (j : q.I) (l : Lane) :
    (r.incoming j).ordinal = j.val ∧ r.observed l j = j.val ∧
    (r.outgoing j).copy.ordinal = j.val ∧ r.parity l j.val = j.val%2 ∧
    r.parity l (j.val+1) = 1 - j.val%2 := by
  obtain ⟨pre,par⟩ := g.atPrefix j.val (by omega)
  have post := (g.atPrefix (j.val+1) j.isLt).1
  have seen (a : Lane) : r.observed a j = j.val := by
    have h := g.acquire a j
    simp only [post,par,Phase.clean,Phase.observedAfter] at h
    exact (Option.some.inj h).symm
  rw [(g.descriptor j).2.2.1,pre,(g.store j).1,g.flip,par,seen,seen]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unique (i j : q.I) (l : Lane) :
    (r.observed l j = (r.incoming i).ordinal ↔ i=j) ∧
    ((r.outgoing i).copy.ordinal = (r.outgoing j).copy.ordinal ↔ i=j) := by
  obtain ⟨a,_,b,_⟩ := g.generation i l
  obtain ⟨_,c,d,_⟩ := g.generation j l
  rw [a,b,c,d]
  exact ⟨⟨fun e => Fin.ext e.symm,fun e => by rw [e]⟩,Fin.ext_iff.symm⟩

theorem full (j : q.I) :
    (r.outgoing j).copy.owner = 0 ∧ (r.outgoing j).committed = true ∧
    (r.outgoing j).effects.done .read = true ∧
    ∃ data, (r.outgoing j).effects = .written data := by
  have d := g.drain j
  simp only [GroupCopy.covers,Bool.and_eq_true,beq_iff_eq] at d
  refine ⟨d.1.1,d.1.2,BulkEffect.full_read d.2,?_⟩
  have f := d.2
  cases h : (r.outgoing j).effects with
  | written x => exact ⟨x,rfl⟩
  | _ => rw [h] at f; contradiction
end Good

-- No incidence of a read-only wait in the strengthened mapping.
theorem readOnly (v : Option Nat) :
    (BulkEffect.read v).done .read = true ∧ (BulkEffect.read v).done .full = false := ⟨rfl,rfl⟩
theorem alias (i : Nat) : (i+2)%2=i%2 ∧ i+2≠i := by omega

def build (q : Q) (bytes : Nat) (early : q.I → Bool)
    (src dst : q.I → Nat) (tile : Nat) : Trace q bytes where
  state := Phase.clean
  parity _ i := i%2
  incoming j := ⟨0,j.val,src j,tile,bytes,some 0⟩
  serviced _ := List.finRange bytes
  early := early
  observed _ j := j.val
  outgoing j := ⟨⟨0,j.val,tile,dst j,bytes,none⟩,true,.written none⟩

theorem good (early : q.I → Bool) (src dst : q.I → Nat) (tile : Nat)
    (pos : 0 < bytes) (gran : bytes%16=0) (le : bytes ≤ 1048575) :
    (build q bytes early src dst tile).Good where
  pos := pos
  granularity := gran
  limit := le
  init := rfl
  zero _ := rfl
  descriptor _ := ⟨rfl,rfl,rfl,rfl⟩
  success j := Phase.success (List.nodup_finRange bytes) List.length_finRange _ _
  acquire _ j := Phase.observedAfter _
  flip _ j := by simp only [build];omega
  store _ := ⟨rfl,rfl,rfl⟩
  drain _ := rfl

#assert_proof_axioms Good.generation
#assert_proof_axioms Good.transaction
#assert_proof_axioms Good.full
#assert_proof_axioms Good.unique
#assert_proof_axioms good
end Trace

end CommVerify.DeepEP.Normal.Q.Tma
