import PackRead

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer}

namespace Pack
variable {x : Origins p L false} {f : Frame x r} {h : Flow f}

structure Scalars (h : Flow f) where
  addr : Nat → Fin 16 → A
  inject : ∀ i j b c, addr i b = addr j c → i = j ∧ b = c
  write : Nat → Fin 16 → E
  read : Nat → Fin 16 → E
  wr : ∀ j, j < (L.jobs r).length → ∀ b, p.access (write j b) = .write ∧
    ¬p.initializes (write j b) ∧ p.address (write j b) = addr (f.row j) b
  exit : Fin 16 → E
  leaves : ∀ j, j < (L.jobs r).length → ∀ b, p.programOrder (write j b) (exit b)
  kernel : ∀ b, e.cause (exit b) h.snap.finish
  rd : ∀ j, j < (L.jobs r).length → ∀ b, let u := read (f.row j) b
    p.access u = .read ∧ p.address u = addr (f.row j) b ∧
      e.cause h.snap.start u ∧ e.cause u h.snap.consumed
  owners : ∀ j, j < (L.jobs r).length → ∀ b w, p.access w = .write →
    p.address w = addr (f.row j) b → p.initializes w ∨ e.cause h.snap.consumed w ∨
      ∃ i, i < (L.jobs r).length ∧ ∃ c, w = write i c

theorem Scalars.exact (s : Scalars h) (api : e.cause h.snap.finish h.snap.start)
    (j : Nat) (hj : j < (L.jobs r).length) (b : Fin 16) :
    Exact p e (s.read (f.row j) b) (s.write j b) := by
  obtain ⟨wr,fresh,wa⟩ := s.wr j hj b
  obtain ⟨rd,ra,first,last⟩ := s.rd j hj b
  have before := f.ok.causeTrans (f.ok.programOrderCausal (s.leaves j hj b))
    (f.ok.causeTrans (s.kernel b) (f.ok.causeTrans api first))
  have rf := f.ok.readsFromUnique rd before (by
    intro w access eq
    have addr := eq.trans ra
    rcases s.owners j hj b w access addr with init | late | ⟨i,hi,c,rfl⟩
    · exact .inr (.inl (f.ok.initializationCoherent access wr (addr.trans wa.symm) init fresh))
    · exact .inr (.inr (f.ok.causeTrans last late))
    · obtain ⟨same,rfl⟩ := s.inject _ _ _ _ (((s.wr i hi c).2.2).symm.trans addr)
      exact .inl (congrArg (fun t => s.write t c) (f.unique hi hj same)))
  exact ⟨rf,(f.ok.valueAgreement rd).trans (congrArg p.writeValue rf)⟩

def key (k : Fin 4) (w : Bool) : Fin 16 :=
  ⟨(if w then 12 else 8)+k.val, by split <;> omega⟩
def rankKey (b : Fin 4) : Fin 16 := ⟨b.val,by omega⟩
def maskKey (b : Fin 4) : Fin 16 := ⟨4+b.val,by omega⟩

def beginAt (d : Fin 2) (r : Peer) (count : Nat) := (8*d.val+r.val)*count

abbrev Loads (E : Type) := Nat → Fin 4 → Bool → Fin 4 → E

def operand (e : Execution E Nat) (u : Loads E) (j : Nat) (k : Fin 4) (w : Bool) :=
  decode (fun b => e.readValue (u j k w b))

def result (e : Execution E Nat) (u : Loads E) (lo count j : Nat) (k : Fin 4) :=
  localize lo count (widen (operand e u j k false))

structure Ordinary (h : Flow f) where
  masks : Masks f
  dst : Fin 2
  count : Nat
  size : 0 < count ∧ count*16 < 2147483648
  load : Loads E
  out : Scalars h
  access : ∀ j, j < (L.jobs r).length → ∀ k w b,
    Slot.Generic f.a (f.wire (top k b w)).slot j (load j k w b)
  -- The warp rendezvous after issuing X, not the later full store wait.
  afterPost : ∀ j, j < (L.jobs r).length → ∀ k w b, Crossing p e (h.post j) (load j k w b)
  writeBack : ∀ j, j < (L.jobs r).length → ∀ k w b,
    p.programOrder (load j k w b) (out.write j (key k w)) ∧
    p.programOrder (load j k false b) (out.write j (key k true))
  metadata : ∀ j, j < (L.jobs r).length → ∀ b,
    p.programOrder (f.load 0 j b) (out.write j (rankKey b)) ∧
    p.programOrder (masks.read 0 j b) (out.write j (maskKey b)) ∧
    p.writeValue (out.write j (rankKey b)) = e.readValue (f.load 0 j b) ∧
    p.writeValue (out.write j (maskKey b)) = e.readValue (masks.read 0 j b)
  transform : ∀ j, j < (L.jobs r).length → ∀ k,
    let id := result e load (beginAt dst r count) count j k
    p.writeValue (out.write j (key k false)) = id ∧
    p.writeValue (out.write j (key k true)) = filterWeight id (operand e load j k true)

#assert_proof_axioms Scalars.exact
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
