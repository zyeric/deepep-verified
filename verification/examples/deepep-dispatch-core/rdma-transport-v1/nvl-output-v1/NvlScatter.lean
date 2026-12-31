import NvlOrigin
import OutputEdges

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer} {cached : Bool}

def byte (cached : Bool) (b : Fin 1536) : Fin (Device.fields cached) :=
  ⟨b.val, by unfold Device.fields; omega⟩

def header (cached : Bool) (i : Fin 4) : Fin (Device.fields cached) :=
  ⟨1536+i.val, by unfold Device.fields; omega⟩

def decode (u : Fin 4 → Nat) := u 0 + 256*(u 1 + 256*(u 2 + 256*u 3))

-- One NVL receiver warp. Each of its lanes reads the source rank before
-- fetching the row cursor. They need not have identical event identities.
structure Frame (x : Origins p L cached) (r : Peer) where
  a : Channel (L.jobs r).length p e
  common : a.stamp = x.stamp
  ok : Consistent p e
  wire : ∀ b, Deposit x r a b
  load : Lane → Nat → Fin 4 → E
  access : ∀ i j, j < (L.jobs r).length → ∀ b,
    Slot.Generic a (wire (header cached b)).slot j (load i j b)
  packed : ∀ j, j < (L.jobs r).length →
    decode (fun b => p.writeValue (x.original r (header cached b) j)) = (which L r j).1.val
  base : Fin 2 → Nat
  disjoint : Split base (L.jobs r)
  row : Nat → Nat
  index : Cursor base (L.jobs r) (fun j => decode (fun b => e.readValue (load 0 j b))) row

variable {x : Origins p L cached}

namespace Frame
variable (f : Frame x r)

theorem selector (i : Lane) (j : Nat) (h : j < (L.jobs r).length) :
    decode (fun b => e.readValue (f.load i j b)) = (L.jobs r)[j].1.val := by
  have eq : (fun b => e.readValue (f.load i j b)) =
      (fun b => p.writeValue (x.original r (header cached b) j)) := by
    funext b
    let w := f.wire (header cached b)
    exact (w.slot.genericRead f.ok j h (f.access i j h b)).2.trans (w.deposit f.ok j h).2.2
  rw [eq,f.packed j h]
  simp [which,List.getElem?_eq_getElem h]

theorem placed (j : Nat) (h : j < (L.jobs r).length) :
    f.row j = place f.base (L.jobs r) j :=
  f.index.placed (f.selector 0) j h

theorem unique {i j : Nat} (hi : i < (L.jobs r).length) (hj : j < (L.jobs r).length)
    (eq : f.row i = f.row j) : i = j := by
  rw [f.placed i hi,f.placed j hj] at eq
  exact place_unique f.disjoint hi hj eq

theorem routed (j : Nat) (hj : j < (L.jobs r).length) :
    let z := (L.jobs r)[j]
    f.row j = f.base z.1 + (Device.routed (traces (offers z.1 r) 0).flatten).idxOf z.2 :=
  (f.placed j hj).trans (place_routed L r f.base hj)
end Frame

-- The API edge is external to device program order. Output.Route below
-- instantiates it using the earlier stream/event/host handoff module.
structure Snapshot (f : Frame x r) where
  finish : E
  start : E
  consumed : E
  exit : E
  addr : Nat → Fin 1536 → A
  inject : ∀ i j b c, addr i b = addr j c → i = j ∧ b = c
  write : Nat → Fin 1536 → E
  read : Nat → Fin 1536 → E
  wr : ∀ j, j < (L.jobs r).length → ∀ b, p.access (write j b) = .write ∧
    ¬p.initializes (write j b) ∧ p.address (write j b) = addr (f.row j) b
  leaves : ∀ j, j < (L.jobs r).length → p.programOrder (f.a.recv.wait j) exit
  kernel : e.cause exit finish
  rd : ∀ j, j < (L.jobs r).length → ∀ b, let u := read (f.row j) b
    p.access u = .read ∧ p.address u = addr (f.row j) b ∧ e.cause start u ∧ e.cause u consumed
  -- Scoped to this channel's image. The rest of this same execution
  -- also contains control, RDMA, shared and NVL writes.
  owners : ∀ j, j < (L.jobs r).length → ∀ b w, p.access w = .write →
    p.address w = addr (f.row j) b → p.initializes w ∨ e.cause consumed w ∨
      ∃ i, i < (L.jobs r).length ∧ ∃ c, w = write i c

namespace Snapshot
variable {f : Frame x r} (s : Snapshot f)

theorem exactOutput (api : e.cause s.finish s.start) (j : Nat) (h : j < (L.jobs r).length)
    (b : Fin 1536) (drain : e.cause (s.write j b) (f.a.recv.wait j)) :
    Exact p e (s.read (f.row j) b) (s.write j b) := by
  obtain ⟨wr,fresh,wa⟩ := s.wr j h b
  obtain ⟨rd,ra,first,last⟩ := s.rd j h b
  have before := f.ok.causeTrans drain (f.ok.causeTrans (f.ok.programOrderCausal (s.leaves j h))
    (f.ok.causeTrans s.kernel (f.ok.causeTrans api first)))
  have rf := f.ok.readsFromUnique rd before (by
    intro w access eq
    have addr := eq.trans ra
    rcases s.owners j h b w access addr with init | late | ⟨i,hi,c,rfl⟩
    · exact .inr (.inl (f.ok.initializationCoherent access wr (addr.trans wa.symm) init fresh))
    · exact .inr (.inr (f.ok.causeTrans last late))
    · obtain ⟨same,rfl⟩ := s.inject _ _ _ _ (((s.wr i hi c).2.2).symm.trans addr)
      exact .inl (congrArg (fun t => s.write t c) (f.unique hi h same)))
  exact ⟨rf,(f.ok.valueAgreement rd).trans (congrArg p.writeValue rf)⟩

#assert_proof_axioms exactOutput
end Snapshot
#assert_proof_axioms Frame.routed
#assert_proof_axioms Frame.selector
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
