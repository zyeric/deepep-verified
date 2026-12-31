import PackStage

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer} {cached : Bool}

namespace Pack
def low (c : Bool) : Fin (Device.fields c) := ⟨1540,by cases c <;> decide⟩

def uses (b k : Nat) : Prop :=
  (b < 1536 ∧ k = b) ∨ (1540 ≤ b ∧ b < 1544 ∧ 1536 ≤ k ∧ k < 1544) ∨
  (1544 ≤ b ∧ k = 1544 + (b-1544)/4)

-- One source rank per domain on this fixed forwarding channel. The
-- ticket-to-token map is supplied by routing, not by the output consumer.
structure Sender (x : Origins p L cached) where
  token : Fin 2 → Nat → Nat
  init : Fin 2 → Nat → Nat → E
  load : Fin 2 → Nat → Nat → E
  source : ∀ s q, q < (x.m s).count → ∀ k, k < limit cached →
    let w := init s (token s q) k
    let u := load s q k
    p.access u = .read ∧ p.access w = .write ∧ p.address u = p.address w ∧ e.cause w u ∧
      ∀ z, p.access z = .write → p.address z = p.address u →
        z = w ∨ e.coherence z w ∨ e.cause u z
  legal : ∀ s q, q < (x.m s).count →
    Legal cached (fun k => p.writeValue (init s (token s q) k))
  path : ∀ s b, Path (x.z s).x ((x.z s).data (x.offset s b))
  before : ∀ s q, q < (x.m s).count → ∀ (b : Fin (Device.fields cached)) k, uses b.val k →
    e.cause (load s q k) ((path s b).put q)
  pack : ∀ s q, q < (x.m s).count → ∀ b,
    p.writeValue ((path s b).put q) = wire s (fun k => e.readValue (load s q k)) b.val
  -- The bitmap control projection is its low byte. Other bytes are zero.
  bitmap : ∀ s q, q < (x.m s).count → (x.back s).replace q =
    ((x.z s).data (x.offset s (low cached))).replace q

variable {x : Origins p L cached}
namespace Sender
variable (a : Sender x)

def input (s : Fin 2) (q k : Nat) := p.writeValue (a.init s (a.token s q) k)
def row (r : Peer) (j : Nat) := a.input (which L r j).1 (which L r j).2

theorem rf (s : Fin 2) (q : Nat) (h : q < (x.m s).count) (k : Nat) (hk : k < limit cached) :
    Exact p e (a.load s q k) (a.init s (a.token s q) k) := by
  obtain ⟨rd,_,_,prior,writers⟩ := a.source s q h k hk
  have ok := (x.z s).x.ok
  have eq := ok.readsFromUnique rd prior writers
  exact ⟨eq,(ok.valueAgreement rd).trans (congrArg p.writeValue eq)⟩

theorem packedByte (s : Fin 2) (q : Nat) (h : q < (x.m s).count) (b : Fin (Device.fields cached)) :
    p.writeValue (((x.z s).data (x.offset s b)).replace q) = wire s (a.input s q) b.val := by
  rw [(a.path s b).arrival ((x.z s).cells (x.offset s b)) q h,a.pack s q h b]
  have val : ∀ k, k < limit cached → e.readValue (a.load s q k) = a.input s q k :=
    fun k hk => (a.rf s q h k hk).2
  have bound := b.isLt
  unfold Device.fields at bound
  unfold limit at val
  have mm : mask (fun k => e.readValue (a.load s q k)) = mask (a.input s q) := by
    unfold mask
    simp only [val 1536 (by split <;> decide),
      val 1537 (by split <;> decide),
      val 1538 (by split <;> decide),
      val 1539 (by split <;> decide),
      val 1540 (by split <;> decide),
      val 1541 (by split <;> decide),
      val 1542 (by split <;> decide),
      val 1543 (by split <;> decide)]
  unfold wire
  rw [mm]
  split
  · exact val _ (by split <;> omega)
  split
  · rfl
  split
  · rfl
  simp only [val (1544 + (b.val-1544)/4) (by split <;> split at bound <;> omega)]

theorem route (s : Fin 2) (q : Nat) (h : q < (x.m s).count) (r : Peer) :
    (s,q) ∈ L.jobs r ↔ a.input s q (1536+r.val) = 1 := by
  have bits := flags (a.legal s q h)
  rw [(x.z s).closeStream.selected r q h]
  unfold Stream.Hit
  rw [a.bitmap s q h,a.packedByte s q h]
  simp only [wire,low, show ¬1540 < 1536 by decide, Nat.lt_irrefl, show 1540 < 1544 by decide, ↓reduceIte, Nat.sub_self,octet,Nat.pow_zero]
  rw [Nat.div_one,Nat.mod_eq_of_lt (show mask (a.input s q) < 256 from bits.1)]
  exact bits.2 r

theorem range (x : Origins p L cached) (r : Peer) (j : Nat) (h : j < (L.jobs r).length) :
    (which L r j).2 < (x.m (which L r j).1).count := by
  let z := which L r j
  have eq : (L.jobs r)[j] = z := by simp [z,which,List.getElem?_eq_getElem h]
  have mem : (z.1,z.2) ∈ L.jobs r := eq ▸ List.getElem_mem h
  rw [← (x.lane z.1).length r]
  exact (List.getElem?_eq_some_iff.mp ((L.covered _ _ _).mpr mem)).choose

theorem origin (r : Peer) (j : Nat) (h : j < (L.jobs r).length) (b : Fin (Device.fields cached)) :
    p.writeValue (x.original r b j) = wire (which L r j).1 (a.row r j) b.val :=
  a.packedByte _ _ (range x r j h) b

include a in
theorem headerValue (r : Peer) (j : Nat) (h : j < (L.jobs r).length) :
    decode (fun b => p.writeValue (x.original r (header cached b) j)) = (which L r j).1.val := by
  have eq : (fun b => p.writeValue (x.original r (header cached b) j)) =
      fun b : Fin 4 => octet (which L r j).1.val b.val := by
    funext b
    rw [a.origin r j h]
    rw [show (header cached b).val = 1536+b.val from rfl]
    unfold wire
    rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  rw [eq]
  exact word _ (by omega)

#assert_proof_axioms rf
#assert_proof_axioms route
#assert_proof_axioms headerValue
end Sender
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
