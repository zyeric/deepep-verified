import OriginAddress

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Origin
open CommVerify.EventGraph Prehead

-- Broad writer inventory BEFORE specializing the rank, direction,
-- channel, field and version. Non-payload writes have a separate case.
inductive Store where
  | pack (s d c : Fin 2) (v : Fin 8) (t b : Nat)
  | put (s d c : Fin 2) (v : Fin 8) (t b : Nat)
  -- Multiple dynamic writes to the same counter keep distinct indices.
  | other (rank off occurrence : Nat)

def valid : Store → Prop
  | .pack _ _ _ _ t b => t < 64 ∧ b < 1584
  | .put s d _ _ t b => s ≠ d ∧ t < 64 ∧ b < 1584
  | .other r off _ => r < 16 ∧ 50688 ≤ off ∧ off < 301696

def loc : Store → Nat × Nat
  | .pack s d c v t b =>
      (8*s.val+v.val,offset ((if s = d then 4 else 0) + 2*c.val + d.val) t b)
  | .put s d c v t b => (8*d.val+v.val,offset (4+2*c.val+s.val) t b)
  | .other rank off _ => (rank,off)

theorem controlOccurrence {r off n j : Nat} (hr : r < 16)
    (lo : 50688 ≤ off) (hi : off < 301696) (ne : n ≠ j) :
    valid (.other r off n) ∧ valid (.other r off j) ∧
    loc (.other r off n) = loc (.other r off j) ∧
    Store.other r off n ≠ Store.other r off j :=
  ⟨⟨hr,lo,hi⟩,⟨hr,lo,hi⟩,rfl,fun eq => ne (Store.other.inj eq).2.2⟩

def packed (s : Fin 2) (q b : Nat) := Store.pack s 1 0 0 q b
def deliveredBy (s : Fin 2) (q b : Nat) :=
  if s = 1 then packed s q b else Store.put s 1 0 0 q b

theorem arrived (s : Fin 2) {q b : Nat} (hq : q < 64) (hb : b < 1584) :
    valid (deliveredBy s q b) ∧ loc (deliveredBy s q b) = (8,arrival s q b) := by
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl|rfl <;> simp [deliveredBy,valid,loc,packed,hq,hb,arrival]

theorem staged {q b : Nat} (hq : q < 64) (hb : b < 1584) :
    valid (packed 0 q b) ∧ loc (packed 0 q b) = (0,staging q b) := by
  exact ⟨⟨hq,hb⟩,rfl⟩

theorem atTarget (s : Fin 2) {q b : Nat} (hb : b < 1584) (u : Store)
    (h : valid u) (eq : loc u = (8,arrival s q b)) :
    ∃ t, t < 64 ∧ t%4 = q%4 ∧ u = deliveredBy s t b := by
  cases u with
  | pack a d c v t i =>
    obtain ⟨ht,hi⟩ := h
    obtain ⟨rank,off⟩ := Prod.mk.inj eq
    obtain ⟨bank,same,rfl⟩ := (sameByte hi hb).mp off
    have av : a = 1 ∧ v = 0 := by omega
    obtain ⟨rfl,rfl⟩ := av
    have ds : d = 1 ∧ c = 0 ∧ s = 1 := by split at bank <;> omega
    obtain ⟨rfl,rfl,rfl⟩ := ds
    exact ⟨t,ht,same,rfl⟩
  | put a d c v t i =>
    obtain ⟨ne,ht,hi⟩ := h
    obtain ⟨rank,off⟩ := Prod.mk.inj eq
    obtain ⟨bank,same,rfl⟩ := (sameByte hi hb).mp off
    have all : d = 1 ∧ v = 0 ∧ c = 0 ∧ a = 0 ∧ s = 0 := by omega
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := all
    exact ⟨t,ht,same,rfl⟩
  | other rank off _ =>
    have lt := bankBound (q:=q) (show 4+s.val < 8 by omega) hb
    have bound : 50688 ≤ off := h.2.1
    have same : off = offset (4+s.val) q b := (Prod.mk.inj eq).2
    omega

theorem atStage {q b : Nat} (hb : b < 1584) (u : Store)
    (h : valid u) (eq : loc u = (0,staging q b)) :
    ∃ t, t < 64 ∧ t%4 = q%4 ∧ u = packed 0 t b := by
  cases u with
  | pack a d c v t i =>
    obtain ⟨ht,hi⟩ := h
    obtain ⟨rank,off⟩ := Prod.mk.inj eq
    obtain ⟨bank,same,rfl⟩ := (sameByte hi hb).mp off
    have all : a = 0 ∧ v = 0 ∧ c = 0 ∧ d = 1 := by split at bank <;> omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := all
    exact ⟨t,ht,same,rfl⟩
  | put _ _ _ _ _ _ =>
    have bank := ((sameByte h.2.2 hb).mp (Prod.mk.inj eq).2).1
    omega
  | other rank off _ =>
    have lt := bankBound (q:=q) (show 1 < 8 by decide) hb
    have bound : 50688 ≤ off := h.2.1
    have same : off = offset 1 q b := (Prod.mk.inj eq).2
    omega

-- A byte projection of the allocation. Inactive stores need not occur.
-- The event associated to an actual Store includes its dynamic ticket.
structure Layout {E A : Type} (p : Program E A Nat) where
  addr : Nat × Nat → A
  distinct : ∀ {u r off}, valid u → r < 16 → off < 50688 →
    addr (loc u) = addr (r,off) → loc u = (r,off)
  write : Store → E
  covers : ∀ w, p.access w = .write → p.initializes w ∨
    (∀ r z, r < 16 → z < 301696 → p.address w ≠ addr (r,z)) ∨
    ∃ u, valid u ∧ w = write u ∧ p.address w = addr (loc u)

variable {E A : Type} {p : Program E A Nat} (m : Layout p)
include m

theorem destinationWriters (s : Fin 2) {q b : Nat} (hb : b < 1584)
    {w : E} (wr : p.access w = .write) (eq : p.address w = m.addr (8,arrival s q b)) :
    p.initializes w ∨ ∃ t, t < 64 ∧ t % 4 = q % 4 ∧ w = m.write (deliveredBy s t b) := by
  rcases m.covers _ wr with h|out|⟨u,hu,source,addr⟩
  · exact .inl h
  · have bound := bankBound (q:=q) (show 4+s.val < 8 by omega) hb
    exact False.elim (out 8 _ (by decide) (Nat.lt_trans bound (by decide)) eq)
  obtain ⟨t,ht,same,rfl⟩ := atTarget s hb u hu
    (m.distinct hu (by decide) (bankBound (show 4+s.val < 8 by omega) hb) (addr.symm.trans eq))
  exact .inr ⟨t,ht,same,source⟩

theorem stagingWriters {q b : Nat} (hb : b < 1584)
    {w : E} (wr : p.access w = .write) (eq : p.address w = m.addr (0,staging q b)) :
    p.initializes w ∨ ∃ t, t < 64 ∧ t % 4 = q % 4 ∧ w = m.write (packed 0 t b) := by
  rcases m.covers _ wr with h|out|⟨u,hu,source,addr⟩
  · exact .inl h
  · have bound := bankBound (q:=q) (show 1 < 8 by decide) hb
    exact False.elim (out 0 _ (by decide) (Nat.lt_trans bound (by decide)) eq)
  obtain ⟨t,ht,same,rfl⟩ := atStage hb u hu
    (m.distinct hu (by decide) (bankBound (show 1 < 8 by decide) hb) (addr.symm.trans eq))
  exact .inr ⟨t,ht,same,source⟩

#assert_proof_axioms controlOccurrence
#assert_proof_axioms destinationWriters
#assert_proof_axioms stagingWriters

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Origin
