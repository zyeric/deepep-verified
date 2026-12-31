import PackSender

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer} {cached : Bool}

namespace Pack
variable {x : Origins p L cached} {f : Frame x r} {h : Flow f}

def flagByte (cache : Bool) (i : Fin 4) : Fin (Device.fields cache) :=
  ⟨1540+i.val, by unfold Device.fields; omega⟩

structure Masks (f : Frame x r) where
  read : Lane → Nat → Fin 4 → E
  access : ∀ l j, j < (L.jobs r).length → ∀ b,
    Slot.Generic f.a (f.wire (flagByte cached b)).slot j (read l j b)

-- The projection is independent of which lane or field happens to
-- be latest. Every member precedes every future *field* overwrite.
def Safe (f : Frame x r) (j : Nat) (u : E) :=
  Slot.Retired f.a j u ∧ ∀ i, j < i → j%4 = i%4 → i < (L.jobs r).length →
    ∀ b, e.cause u ((f.wire b).slot.put i)

theorem safe {j : Nat} {u : E} (done : Slot.Retired f.a j u) : Safe f j u :=
  ⟨done,fun i lt same hi b => (f.wire b).slot.protect f.ok done i lt same hi⟩

structure Read (a : Sender x) (f : Frame x r) (j : Nat)
    (b : Fin (Device.fields cached)) (u : E) : Prop where
  rf : Exact p e u ((f.wire b).slot.put j)
  value : e.readValue u = wire (which L r j).1 (a.row r j) b.val
  safe : Safe f j u

theorem generic (a : Sender x) {j : Nat} (hj : j < (L.jobs r).length)
    {b : Fin (Device.fields cached)} {u : E} (access : Slot.Generic f.a (f.wire b).slot j u) :
    Read a f j b u := by
  have read := (f.wire b).slot.genericRead f.ok j hj access
  exact ⟨read,read.2.trans (((f.wire b).deposit f.ok j hj).2.2.trans (a.origin r j hj b)),
    safe (fun i lt paid hi => (access.leave i lt paid hi).ordered f.ok)⟩

structure Basic (a : Sender x) (h : Flow f) (m : Masks f) : Prop where
  chain : h.Delivered
  selected : ∀ s q, q < (x.m s).count → ∀ i : Peer,
    (s,q) ∈ L.jobs i ↔ a.input s q (1536+i.val) = 1
  payload : ∀ j, j < (L.jobs r).length → ∀ b,
    e.readValue (h.snap.read (f.row j) b) = a.row r j b.val ∧ Safe f j (h.service b j)
  rank : ∀ j, j < (L.jobs r).length → ∀ l b, Read a f j (header cached b) (f.load l j b)
  bitmap : ∀ j, j < (L.jobs r).length → ∀ l b, Read a f j (flagByte cached b) (m.read l j b)

theorem basic (a : Sender x) (m : Masks f) (api : e.cause h.snap.finish h.snap.start) :
    Basic a h m := by
  refine ⟨h.close api,a.route,?_,fun j hj l b => generic a hj (f.access l j hj b),
    fun j hj l b => generic a hj (m.access l j hj b)⟩
  intro j hj b
  have link := h.linked api j hj b
  refine ⟨link.value.trans ((a.origin r j hj _).trans ?_),safe link.retired⟩
  rw [show (byte cached b).val = b.val from rfl,wire,ite_eq_left b.isLt]

#assert_proof_axioms basic
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
