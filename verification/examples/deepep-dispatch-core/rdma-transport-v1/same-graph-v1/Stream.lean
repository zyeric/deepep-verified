import PhaseLedger
import SlotRead

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open CommVerify.EventGraph Prehead

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
  {m : Group} {xs : List Entry} {ops : Entry → Prehead.Scan}
  {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}

abbrev laneOf (s : Fin 2) : Lane := ⟨s.val,by omega⟩

-- Per-source control projection of a warp. The ledger is shared by both
-- sources. A caller supplies neither generation numbers nor the one-step
-- bound required by the old wait interface.
structure Sites (m : Group) (p : Program E A Nat) (e : Execution E Nat)
    (offers : Fin 2 → Peer → Offers) (pc : Fin 2 → Peer → Lane → Nat → E) (s : Fin 2) where
  length : ∀ r, (traces (offers s r) 0).flatten.length = m.count
  po : ∀ r i a b, Live m.count (traces (offers s r) i) (laneOf s) i a →
    Live m.count (traces (offers s r) i) (laneOf s) i b → a < b →
    p.programOrder (pc s r i a) (pc s r i b)
  sync : ∀ r v, (∀ i, reaches m.count v (traces (offers s r) i)) →
    ∀ j, (0 : Lane) ≠ j → e.cause (pc s r 0 (epoch m.count v)) (pc s r j (epoch m.count v))
  mask : ∀ r q, q < m.count → p.access (pc s r 0 (4*q+2)) = .read
  -- The projected metadata word is the bitmap. A selected byte projection
  -- can instead use a separate metadata cell and byte-specific Returns.
  branch : ∀ r q, q < m.count → (traces (offers s r) 0).flatten[q]? =
    some ((e.readValue (pc s r 0 (4*q+2))).testBit r.val)

variable {s : Fin 2} (lane : Sites m p e offers pc s) (L : Ledger e offers pc)

def Sites.forward : Forward m p e where
  owner := laneOf s
  offers := offers s
  length := lane.length
  atPC := pc s
  po := lane.po
  sync := lane.sync
  payload := L.payload s
  maskRead := lane.mask
  issued := L.issued s
  generation := L.generation s
  tx := L.tx
  observed := L.observed s
  serviced := L.serviced s
  waited := L.waited s

-- Each serviced byte has its own write site. The generic route read is
-- separate even if it overlaps the queried part of the payload.
structure Stream (lane : Sites m p e offers pc s) (L : Ledger e offers pc)
    (back : Return m xs p e) (ops : Entry → Prehead.Scan) where
  x : Run (lane.forward L) back ops
  metadata : Metadata x
  again : Ledger.Reissue L p x.stamp
  -- Padding contributes to the transaction but local packing does
  -- not define it. Only real fields have a current-value contract.
  fields : Nat
  positive : 0 < fields
  fits : fields ≤ L.bytes
  data : Fin fields → Return m xs p e
  cells : ∀ b, Cell x (data b)
  reads : ∀ r q, (s,q) ∈ L.jobs r → ∀ b : Fin fields,
    p.access (L.service s r q (Fin.castLE fits b)) = .read ∧
    p.address (L.service s r q (Fin.castLE fits b)) = p.address ((data b).replace q)
  proxy : ∀ r q, (s,q) ∈ L.jobs r → ∀ b : Fin fields,
    Import x r q (L.service s r q (Fin.castLE fits b))
  issuer : ∀ r q (mem : (s,q) ∈ L.jobs r) b,
    (proxy r q mem b).issue = again.issue r ((L.jobs r).idxOf (s,q))

namespace Stream
variable {lane L} {back : Return m xs p e} (z : Stream lane L back ops)

def Hit (back : Return m xs p e) (r : Peer) (q : Nat) :=
  (p.writeValue (back.replace q)).testBit r.val = true

-- The old module's coverage of uses, with no externally supplied
-- same-generation assumption. Both directions share the same execution.
structure Result : Prop where
  route : ∀ r q, q < m.count → Exact p e (pc s r 0 (4*q+2)) (back.replace q)
  selected : ∀ r q, q < m.count → ((s,q) ∈ L.jobs r ↔ Hit back r q)
  phase : ∀ r q, q < m.count → Hit back r q → ∃ g : Fin (L.jobs r).length,
    (L.jobs r)[g] = (s,q) ∧ L.generation s r q = g.val ∧ L.observed s r q = g.val ∧
    (∀ b, Exact p e (L.service s r q (Fin.castLE z.fits b)) ((z.data b).replace q)) ∧
    (∀ b, e.cause (L.service s r q b) (L.tx r g.val)) ∧
      e.cause (L.tx r g.val) (pc s r 0 (4*q+3))
  next : ∀ r (g j : Fin (L.jobs r).length), g.val+1 = j.val →
    let a := (L.jobs r)[g]
    let d := (L.jobs r)[j]
    ∀ b c, z.x.stamp (L.service a.1 r a.2 b) < z.x.stamp (L.service d.1 r d.2 c)
  credit : Protected back (lane.forward L) ∧ ∀ b, Protected (z.data b) (lane.forward L)
  active : ∀ a ∈ xs, ∀ r, ∀ j : Fin (m.rows 0).length, (m.rows 0)[j].head = a.2.1 →
    ∃ k, ops a r = some k ∧ a.2.1 ≤ k ∧ k ≤ j.val
  signal : ∀ r q, q < m.count → ∃ i, 2*i < m.count ∧ q/2 ≤ i ∧
    e.readsFrom (z.x.tail.poll r q) = z.x.tail.signal i ∧
    e.readValue (z.x.tail.poll r q) = limit m.count i ∧
    e.cause (z.x.tail.signal i) (z.x.tail.poll r q)

theorem closeStream : z.Result := by
  have choose : ∀ r q, q < m.count → ((s,q) ∈ L.jobs r ↔ Hit back r q) := by
    intro r q inside
    rw [← L.covered,lane.branch r q inside]
    have correct := (z.metadata.exactRead r q inside).2
    change e.readValue (pc s r 0 (4*q+2)) = _ at correct
    rw [correct]
    simp [Hit]
  refine ⟨z.metadata.exactRead,choose,?_,L.beforeNext z.x.ok z.x.mono z.again,⟨z.metadata.toCell.protects,fun b => (z.cells b).protects⟩,
    fun _ ha r j => z.metadata.active ha r j,fun r q lt =>
      z.x.tail.identify z.x.ok r q lt (z.x.pass r q lt)⟩
  intro r q bound bit
  have mem := (choose r q bound).mpr bit
  obtain ⟨g,src,gen,obs⟩ := L.atHit s r q ((L.covered _ _ _).mpr mem)
  refine ⟨g,src,gen,obs,?_,?_,?_⟩
  · intro b
    have typed := z.reads r q mem b
    exact payloadExact (z.cells b) r q bound ⟨mem,Fin.castLE z.fits b,rfl⟩
      typed.1 typed.2 (z.proxy r q mem b)
  · intro b; simpa only [src] using L.notify r g b
  · simpa only [src] using L.resume r g

#assert_proof_axioms closeStream
end Stream
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
