import FinalRead
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

def prefixCount (source : Nat → Nat) (l : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixCount source l n + if source n = l then 1 else 0

def traces (b : Frame) :=
  ∀ j : J, prefixCount (fun i => (b.src i).val) (b.src j).val j.val = b.q j

def laneSource (X : History) (l : Fin 32) (i : Nat) :=
  X.readValue (embed (.dense (.load i (.header l 0))))

-- Only source lanes 0 and 1 carry a live per-domain counter. Each lane
-- updates from its own load. Every issuing lane selects via its own shuffle.
def cursor (X : History) (l : Fin 32) (j : Nat) :=
  128*l.val + 64 + prefixCount (laneSource X l) l.val j

def scatter (X : History) (j : J) (l : Fin 32) :=
  cursor X ⟨laneSource X l j % 32,by omega⟩ j

structure Profile (b : Frame) : Prop extends Layout b where
  ends : Layout.ends b
  prefixOK : traces b

namespace Run
variable {b : Frame} {x y : Body} {z : Old} {v : Values} {X : History} (e : Run b x y z v X)
include e

omit e in
theorem token (h : Layout b) (j : J) :
    let r := b.s.row j
    r.token / 128 = (b.src j).val ∧ r.token % 128 = 64 + b.q j ∧
    dst b j = 128*(b.src j).val + (64+b.q j) ∧ 64 ≤ dst b j % 128 ∧ dst b j < 256 := by
  obtain ⟨small,_,token,target,_⟩ := h.valid.fits j
  dsimp only [dst];omega

theorem lane (h : Layout b) (j : J) (l : Fin 32) :
    laneSource X l j = (b.src j).val :=
  ((e.joint.arrived j (h.valid.bound j)).2.1 l).1.trans (token h j).1

theorem count (h : Layout b) (l : Fin 32) (j : Nat) (hi : j ≤ 128) :
    prefixCount (laneSource X l) l.val j = prefixCount (fun i => (b.src i).val) l.val j := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [prefixCount,prefixCount,ih (by omega)]
    have t : laneSource X l n = (b.src n).val := e.lane h ⟨n,hi⟩ l
    rw [t]

theorem row (h : Profile b) (j : J) (l : Fin 32) : scatter X j l = dst b j := by
  unfold scatter cursor
  rw [e.count h.toLayout _ _ (by omega)]
  dsimp only
  rw [e.lane h.toLayout, Nat.mod_eq_of_lt (show (b.src j).val < 32 by omega),h.prefixOK j]
  have same := (token h.toLayout j).2.2.1
  omega

#assert_proof_axioms row
end Run
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
