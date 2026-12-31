import ECStage

/-!
A physical candidate need not be the writer of a *consumed* row.
Name an issued copy at its actual pre-cut tick. If the row is absent
from the consumed prefix, the merged counter puts it strictly after
every consumed row at the same owner. Local handoffs, separately
supplied, turn the control result into an event-graph exclusion.
-/
namespace EveningC.Reuse
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Use)
open CommVerify.EventGraph

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat} {E A : Type}
  {P : Program E A Nat} {X : Execution E Nat} {m : Direct.Map v d n E A}
  {w : Gear v d n E A} {x y : Row v d n} {f : F} {t : Stage} {z : E}
  {s : S} {q j b : Nat}

def InFlight (x : Row v d n) (j : Nat) :=
  taken (v.channel x.item.point.channel) d x.r n ≤ j

def IssuedAt (x : Row v d n) (s : S) (q j b : Nat) :=
  b < n ∧ Copy (v.channel x.item.point.channel) d x.r s q j b

theorem splitCopy (next : IssuedAt x s q j b) :
    (∃ y : Row v d n, Owner x y ∧ y.item.point.index = j ∧ y.item.clock = b ∧
      y.item.source = s ∧ y.item.ticket = q) ∨ InFlight x j := by
  by_cases done : j < taken (v.channel x.item.point.channel) d x.r n
  · obtain ⟨token,hit,id⟩ := (B.slice x.item.point.channel).atTicket next.2.range
    exact .inl ⟨⟨x.r,⟨⟨x.item.point.channel,j⟩,s,q,token,b⟩,⟨hit,id,next.2,done⟩⟩,
      ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact .inr (Nat.le_of_not_gt done)

theorem InFlight.later (h : InFlight x j) : x.item.point.index < j :=
  Nat.lt_of_lt_of_le x.actual.consumed h

theorem InFlight.noRow (h : InFlight x j) (same : Owner x y) : y.item.point.index ≠ j := by
  have present : y.item.point.index < taken (v.channel y.item.point.channel) d y.r n :=
    y.actual.consumed
  rw [← same.1,← same.2] at present
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le present h)

abbrev Fills (E : Type) := D → R → Nat → F → E

structure ForwardWrites (P : Program E A Nat) (X : Execution E Nat)
    (w : Gear v d n E A) (put : Fills E) : Prop where
  align : ∀ (x : Row v d n) f, put x.item.point.channel x.r x.item.point.index f = w.fill x f
  returns : ∀ x f, Link P X (w.pull x f) (w.drain x)
  resume : ∀ x i, At x i → ∀ s q j b, IssuedAt x s q j b → InFlight x j → i.wait < b →
    ∀ f, Link P X (w.drain x) (put x.item.point.channel x.r j f)
  all : ∀ x f z, P.access z = .write → P.address z = w.place x f →
    P.initializes z ∨ ∃ s q j b, IssuedAt x s q j b ∧ z = put x.item.point.channel x.r j f

variable {put : Fills E}

theorem ForwardWrites.later (h : ForwardWrites P X w put)
    (cold : v.state 0 = Pair.initial B) (ok : Consistent P X)
    (next : IssuedAt x s q j b) (live : InFlight x j) (f : F) :
    X.cause (w.pull x f) (put x.item.point.channel x.r j f) := by
  obtain ⟨i,row⟩ := line cold x.actual
  have lt := stagingCopy row.path next.2 live.later
  exact (Link.trans (h.returns x f) (h.resume x i row s q j b next live lt f)).cause ok

/-- This is the cover field of Buffer. No Capture, Buffer or readsFrom
hypothesis is used in its derivation. -/
theorem ForwardWrites.cover (h : ForwardWrites P X w put)
    (cold : v.state 0 = Pair.initial B) (ok : Consistent P X) :
    ∀ x f z, P.access z = .write → P.address z = w.place x f →
      P.initializes z ∨ (∃ y, Owner x y ∧ z = w.fill y f) ∨
        X.coherence z (w.fill x f) ∨ X.cause (w.pull x f) z := by
  intro x f z store loc
  rcases h.all x f z store loc with init | ⟨s,q,j,b,site,rfl⟩
  · exact .inl init
  rcases splitCopy site with ⟨y,same,idx,_⟩ | live
  · exact .inr (.inl ⟨y,same,by rw [same.1,same.2,← idx,h.align]⟩)
  · exact .inr (.inr (.inr (h.later cold ok site live f)))

/-- Applicable to RDMA or peer cells in larger graphs. A candidate can
be ruled out by an ordered route through a non-consumed access. This
does not construct a Plane, whose cover field requires a consumed row. -/
def Side (X : Execution E Nat) (m : Direct.Map v d n E A)
    (x : Row v d n) (t : Stage) (z : E) :=
  z = m.writer x t ∨ X.cause z (m.writer x t) ∨ X.cause (m.read x t) z

theorem classified (ok : Consistent P X) (ord : Ordered X m) (same : cell y t = cell x t) :
    Side X m x t (m.writer y t) := by
  rcases Nat.lt_trichotomy (ticket y t) (ticket x t) with lt|eq|gt
  · exact .inr (.inl (by
      have supplied := ord.supply y t
      have recycled := ord.recycle y x t same lt
      exact ok.causeTrans supplied recycled))
  · exact .inl (by rw [Direct.Map.writer,Direct.Map.writer,same,eq])
  · exact .inr (.inr (ord.recycle x y t same.symm gt))

theorem sideCurrent (ok : Consistent P X)
    (load : P.access (m.read x t) = .read) (store : P.access (m.writer x t) = .write)
    (reg : ¬ P.initializes (m.writer x t))
    (same : P.address (m.read x t) = P.address (m.writer x t))
    (before : X.cause (m.writer x t) (m.read x t))
    (all : ∀ z, P.access z = .write → P.address z = P.address (m.read x t) →
      P.initializes z ∨ Side X m x t z) :
    X.readsFrom (m.read x t) = m.writer x t := by
  apply ok.readsFromUnique load before
  intro z typed addr
  rcases all z typed addr with init | target | older | later
  · exact .inr (.inl (ok.initializationCoherent typed store (addr.trans same) init reg))
  · exact .inl target
  · exact .inr (.inl (ok.causalWritesCoherent typed store (addr.trans same) older))
  · exact .inr (.inr later)

def peerWrite (m : Direct.Map v d n E A) (x : Row v d n) (j : Nat) (f : F) :=
  m.write (.nvl x.item.point.channel x.r (j%4) f) j

structure PeerWrites (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (w : Gear v d n E A) : Prop where
  done : ∀ x u, Link P X (m.read x (.slot u)) (w.finish x)
  resume : ∀ x i, At x i → ∀ s q j b, IssuedAt x s q j b → InFlight x j →
    x.item.point.index%4 = j%4 → i.finish < b → ∀ f, Link P X (w.finish x) (peerWrite m x j f)
  all : ∀ x u z, P.access z = .write → P.address z = P.address (m.read x (.slot u)) →
    P.initializes z ∨ ∃ s q j b, IssuedAt x s q j b ∧ x.item.point.index%4 = j%4 ∧
      z = peerWrite m x j u.field

theorem PeerWrites.later (h : PeerWrites P X m w)
    (cold : v.state 0 = Pair.initial B) (ok : Consistent P X)
    (next : IssuedAt x s q j b) (live : InFlight x j)
    (slot : x.item.point.index%4 = j%4) (u : Use) :
    X.cause (m.read x (.slot u)) (peerWrite m x j u.field) := by
  obtain ⟨i,row⟩ := line cold x.actual
  have lt := (peerCopy row next.2 live.later slot).1
  exact (Link.trans (h.done x u) (h.resume x i row s q j b next live slot lt u.field)).cause ok

theorem PeerWrites.cover (h : PeerWrites P X m w)
    (cold : v.state 0 = Pair.initial B) (ok : Consistent P X) (ord : Ordered X m)
    (x : Row v d n) (u : Use) :
    ∀ z, P.access z = .write → P.address z = P.address (m.read x (.slot u)) →
      P.initializes z ∨ Side X m x (.slot u) z := by
  intro z store loc
  rcases h.all x u z store loc with init | ⟨s,q,j,b,site,slot,rfl⟩
  · exact .inl init
  rcases splitCopy site with ⟨y,same,idx,_⟩ | live
  · have place : cell y (.slot u) = cell x (.slot u) := by
      simp only [cell,← same.1,← same.2,idx,slot]
    have eq : peerWrite m x j u.field = m.writer y (.slot u) := by
      rw [Direct.Map.writer,place,peerWrite,ticket,idx]
      simp only [cell,slot]
    rw [eq]
    exact .inr (classified ok ord place)
  · exact .inr (.inr (.inr (h.later cold ok site live slot u)))

#assert_proof_axioms splitCopy
#assert_proof_axioms InFlight.noRow
#assert_proof_axioms ForwardWrites.later
#assert_proof_axioms ForwardWrites.cover
#assert_proof_axioms classified
#assert_proof_axioms sideCurrent
#assert_proof_axioms PeerWrites.later
#assert_proof_axioms PeerWrites.cover
#print axioms ForwardWrites.cover
#print axioms PeerWrites.cover
end EveningC.Reuse
