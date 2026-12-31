import NvlRead
import DeviceBind
import RankPlace

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer} {cached : Bool}

-- Two full RDMA streams bound to a common warp trace. In particular
-- the service events used as the sources of the first TMA are fixed.
structure Origins (p : Program E A Nat) (L : Ledger e offers pc) (cached : Bool) where
  m : Fin 2 → Group
  xs : Fin 2 → List Entry
  ops : Fin 2 → Entry → Prehead.Scan
  lane : ∀ s, Sites (m s) p e offers pc s
  back : ∀ s, Return (m s) (xs s) p e
  z : ∀ s, Stream (lane s) L (back s) (ops s)
  size : ∀ s, (z s).fields = Device.fields cached
  stamp : E → Nat
  agree : ∀ s, (z s).x.stamp = stamp
  issue : Peer → Nat → E
  issued : ∀ s, (z s).again.issue = issue

def which (L : Ledger e offers pc) (r : Peer) (j : Nat) :=
  ((L.jobs r)[j]?).getD (0,0)

def readyAt (L : Ledger e offers pc) (r : Peer) (j : Nat) :=
  pc (which L r j).1 r 0 (4*(which L r j).2+3)

namespace Origins
variable (x : Origins p L cached)

def offset (s : Fin 2) (b : Fin (Device.fields cached)) : Fin (x.z s).fields :=
  Fin.cast (x.size s).symm b

def original (r : Peer) (b : Fin (Device.fields cached)) (j : Nat) : E :=
  let z := which L r j
  ((x.z z.1).data (x.offset z.1 b)).replace z.2

def fetch (r : Peer) (b : Fin (Device.fields cached)) (j : Nat) : E :=
  let z := which L r j
  L.service z.1 r z.2 (Fin.castLE (x.z z.1).fits (x.offset z.1 b))

theorem atJob (r : Peer) (b : Fin (Device.fields cached)) (j : Nat) (hj : j < (L.jobs r).length) :
    Exact p e (x.fetch r b j) (x.original r b j) ∧
    e.cause (x.fetch r b j) (L.tx r j) ∧ e.cause (L.tx r j) (readyAt L r j) := by
  let z := which L r j
  have eq : (L.jobs r)[j] = z := by simp [z,which,List.getElem?_eq_getElem hj]
  have mem : (z.1,z.2) ∈ L.jobs r := eq ▸ List.getElem_mem hj
  have inRange : z.2 < (x.m z.1).count := by
    rw [← (x.lane z.1).length r]
    exact (List.getElem?_eq_some_iff.mp ((L.covered _ _ _).mpr mem)).choose
  have hit := ((x.z z.1).closeStream.selected r z.2 inRange).mp mem
  obtain ⟨_,_,_,_,sources,_⟩ := (x.z z.1).closeStream.phase r z.2 inRange hit
  have fin : (L.jobs r)[(⟨j,hj⟩ : Fin (L.jobs r).length)] = z := eq
  refine ⟨sources (x.offset z.1 b),?_,?_⟩
  · have edge := L.notify r ⟨j,hj⟩ (Fin.castLE (x.z z.1).fits (x.offset z.1 b))
    simpa only [fin,fetch,z] using edge
  · simpa only [fin,readyAt,z] using L.resume r ⟨j,hj⟩

#assert_proof_axioms atJob
end Origins

-- A forwarding warp deposits one byte per hit into the corresponding
-- NVL position. Reissue is the SAME event table as in the RDMA stream.
structure Deposit (x : Origins p L cached) (r : Peer)
    (a : Channel (L.jobs r).length p e) (b : Fin (Device.fields cached)) where
  cells : Versions (L.jobs r).length 4 p
  tile : Tile (L.jobs r).length p e a.send (x.fetch r b) (L.tx r) (readyAt L r) cells.put
  emit : tile.emit = a.emit
  reissue : tile.reissue = x.issue r
  overwrite : ∀ j, 4 ≤ j → j < (L.jobs r).length →
    p.programOrder (a.queue.poll j) (a.reserve j) → p.programOrder (a.reserve j) (a.emit j) →
    e.cause (a.queue.poll j) (cells.put j)

namespace Deposit
variable {x : Origins p L cached} {a : Channel (L.jobs r).length p e} {b : Fin (Device.fields cached)}
  (d : Deposit x r a b)

def slot : Slot a where
  toVersions := d.cells
  drain q hq := (d.tile.out.done q hq).2
  overwrite := d.overwrite

theorem deposit (ok : Consistent p e) (j : Nat) (hj : j < (L.jobs r).length) :
    Exact p e (x.fetch r b j) (x.original r b j) ∧
    Exact p e (d.tile.take j) (d.tile.shared.put j) ∧
    p.writeValue (d.slot.put j) = p.writeValue (x.original r b j) := by
  have upstream := (x.atJob r b j hj).1
  obtain ⟨rf,val,_⟩ := d.tile.relay ok (fun q h => (x.atJob r b q h).2.2) j hj
  exact ⟨upstream,rf,val.trans upstream.2⟩

#assert_proof_axioms deposit
end Deposit
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
