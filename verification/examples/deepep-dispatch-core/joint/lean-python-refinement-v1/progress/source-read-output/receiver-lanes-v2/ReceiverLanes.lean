import CommVerify.EventGraph
import CommVerify.ProofAudit

open CommVerify.EventGraph

namespace N9.ReceiverLanes

abbrev Lane := Fin 32
abbrev Byte := Fin 568

/-- One consumed ticket. batchFirst is the head at the last successful
poll, not the beginning of the writer's last publication. -/
structure Ticket where
  q : Nat
  batchFirst : Nat
  poll : Lane → Nat
  write : Byte → Nat
  read : Lane → Byte → Nat
  issue : Nat
  post : Nat
  previous : Nat

/-- All actual reads of the source slot. Lane zero issues the async
read. Each generic load contributes every byte it accesses. -/
def Accessed (l : Lane) (b : Byte) : Prop :=
  (b.val < 528 ∧ l = 0) ∨ (528 ≤ b.val ∧ b.val < 536) ∨
  (536 ≤ b.val ∧ l.val = (b.val - 536) % 16 / 4)

/-- Projection onto the bytes used by the fixed aligned, two-source,
four-TopK computation. Requires defined execution independently. -/
def Needed (l : Lane) (b : Byte) : Prop :=
  Accessed l b ∧ (528 ≤ b.val → b.val < 536 → l = 0 ∨ (l.val < 4 ∧ b.val < 532))

variable {A : Type} {p : Program Nat A Nat} {x : Execution Nat Nat} {t : Ticket}

def Covered (x : Execution Nat Nat) (t : Ticket) : Prop :=
  t.batchFirst = t.q → ∀ l : Lane, l ≠ 0 → l.val < 4 → t.q < x.readValue (t.poll l)

def AllCovered (x : Execution Nat Nat) (t : Ticket) : Prop :=
  t.batchFirst = t.q → ∀ l : Lane, l ≠ 0 → t.q < x.readValue (t.poll l)

/-- Publish *each* qualifying write of this tail word, including duplicates.
The exporting proxy edge is an obligation of the publication provider. -/
def Published (p : Program Nat A Nat) (x : Execution Nat Nat) (t : Ticket) : Prop :=
  ∀ s, p.access s = .write → p.address s = p.address (t.poll 0) →
    t.q < p.writeValue s → p.release s ∧ ∀ b, x.cause (t.write b) s

/-- Issue-to-effect within an already proxy-valid projection. This does
not check the async proxy import, which must be justified outside EventGraph. -/
def Imported (x : Execution Nat Nat) (t : Ticket) : Prop :=
  ∀ b : Byte, b.val < 528 → x.cause t.issue (t.read 0 b)

structure Control (p : Program Nat A Nat) (x : Execution Nat Nat) (t : Ticket) : Prop where
  head : t.batchFirst ≤ t.q
  guard : t.q < x.readValue (t.poll 0)
  pollRead : ∀ l, p.access (t.poll l) = .read
  same : ∀ l, p.address (t.poll l) = p.address (t.poll 0)
  acquire : ∀ l, p.acquire (t.poll l)
  scope : ∀ l, p.scopeCompatible (x.readsFrom (t.poll l)) (t.poll l)
  issue : p.programOrder (t.poll 0) t.issue
  metadata : ∀ l (b : Byte), 528 ≤ b.val → b.val < 536 →
    p.programOrder (t.poll l) (t.read l b)
  post : p.programOrder (t.poll 0) t.post
  topk : ∀ l (b : Byte), Accessed l b → 536 ≤ b.val → x.cause t.post (t.read l b)
  previous : t.batchFirst < t.q → p.programOrder (t.poll 0) t.previous
  next : t.batchFirst < t.q → ∀ l (b : Byte), 528 ≤ b.val → b.val < 536 →
    x.cause t.previous (t.read l b)
  data : ∀ l b, Accessed l b → p.access (t.read l b) = .read

structure Mapping (p : Program Nat A Nat) (x : Execution Nat Nat) (t : Ticket) : Prop
    extends Control p x t where
  published : Published p x t
  imported : Imported x t

def Census (p : Program Nat A Nat) (x : Execution Nat Nat) (t : Ticket) : Prop :=
  ∀ l b, Accessed l b → ∀ z, p.access z = .write → p.address z = p.address (t.read l b) →
    z = t.write b ∨ x.coherence z (t.write b) ∨ x.cause (t.read l b) z


/-- For each *first* metadata read, some actual, covering acquire can
reach that byte. Includes self program order and a pre-read warp join.
A later barrier and a register broadcast do not supply such an edge. -/
def Routed (x : Execution Nat Nat) (t : Ticket) : Prop :=
  t.batchFirst = t.q → ∀ l (b : Byte), 528 ≤ b.val → b.val < 536 →
    ∃ j, t.q < x.readValue (t.poll j) ∧ x.cause (t.poll j) (t.read l b)

/-- The read's *own* RF is used. Equal values need not be equal releases. -/
theorem acquired (ok : Consistent p x) (m : Control p x t)
    (publication : Published p x t) (j : Lane)
    (gt : t.q < x.readValue (t.poll j)) (b : Byte) :
    x.cause (t.write b) (t.poll j) := by
  have rd := m.pollRead j
  rw [ok.valueAgreement rd] at gt
  obtain ⟨rel, pub⟩ := publication _ (ok.rfIsWrite rd)
    ((ok.rfSameAddress rd).trans (m.same j)) gt
  exact ok.causeTrans (pub b) (ok.directSyncCausal rd rel (m.acquire j) (m.scope j))

private theorem orderedAt (ok : Consistent p x) (m : Control p x t)
    (publication : Published p x t)
    (l : Lane) (b : Byte) (access : Accessed l b)
    (payload : b.val < 528 → x.cause t.issue (t.read 0 b))
    (first : t.batchFirst = t.q → 528 ≤ b.val → b.val < 536 →
      ∃ j, t.q < x.readValue (t.poll j) ∧ x.cause (t.poll j) (t.read l b)) :
    x.cause (t.write b) (t.read l b) := by
  have leader := acquired ok m publication 0 m.guard b
  rcases access with ⟨lo,rfl⟩ | ⟨lo,hi⟩ | ⟨lo,own⟩
  · exact ok.causeTrans leader
      (ok.causeTrans (ok.programOrderCausal m.issue) (payload lo))
  · rcases Nat.lt_or_eq_of_le m.head with prev | eq
    · exact ok.causeTrans leader
        (ok.causeTrans (ok.programOrderCausal (m.previous prev)) (m.next prev l b lo hi))
    · obtain ⟨j,gt,edge⟩ := first eq lo hi
      exact ok.causeTrans (acquired ok m publication j gt b) edge
  · exact ok.causeTrans leader (ok.causeTrans (ok.programOrderCausal m.post)
      (m.topk l b (.inr (.inr ⟨lo,own⟩)) lo))

theorem orderedRouted (ok : Consistent p x) (m : Mapping p x t) (r : Routed x t) :
    ∀ l b, Accessed l b → x.cause (t.write b) (t.read l b) :=
  fun l b h => orderedAt ok m.toControl m.published l b h (m.imported b) (fun eq => r eq l b)

theorem uniqueSourceRouted (ok : Consistent p x) (m : Mapping p x t)
    (r : Routed x t) (w : Census p x t) :
    ∀ l b, Accessed l b → x.readsFrom (t.read l b) = t.write b :=
  fun l b h => ok.readsFromUnique (m.data l b h) (orderedRouted ok m r l b h) (w l b h)

theorem route (ok : Consistent p x) (m : Control p x t) (c : AllCovered x t) :
    Routed x t := by
  intro eq l b lo hi
  refine ⟨l, ?_, ok.programOrderCausal (m.metadata l b lo hi)⟩
  by_cases z : l = 0
  · exact z.symm ▸ m.guard
  · exact c eq l z

theorem orderedGenericRouted (ok : Consistent p x) (ctl : Control p x t)
    (pub : Published p x t) (r : Routed x t) :
    ∀ l b, Accessed l b → 528 ≤ b.val → x.cause (t.write b) (t.read l b) :=
  fun l b h hi => orderedAt ok ctl pub l b h (fun lo => False.elim (Nat.not_lt_of_ge hi lo))
    (fun eq => r eq l b)

theorem orderedGeneric (ok : Consistent p x) (ctl : Control p x t)
    (pub : Published p x t) (cov : AllCovered x t) :
    ∀ l b, Accessed l b → 528 ≤ b.val → x.cause (t.write b) (t.read l b) :=
  orderedGenericRouted ok ctl pub (route ok ctl cov)

theorem routeJoined (ok : Consistent p x) (m : Control p x t) (join : Nat)
    (pre : t.batchFirst = t.q → p.programOrder (t.poll 0) join)
    (post : t.batchFirst = t.q → ∀ l (b : Byte), 528 ≤ b.val → b.val < 536 →
      x.cause join (t.read l b)) : Routed x t :=
  fun eq l b lo hi => ⟨0,m.guard,ok.causeTrans (ok.programOrderCausal (pre eq))
    (post eq l b lo hi)⟩

theorem orderedAll (ok : Consistent p x) (m : Mapping p x t) (c : AllCovered x t) :
    ∀ l b, Accessed l b → x.cause (t.write b) (t.read l b) :=
  orderedRouted ok m (route ok m.toControl c)

theorem uniqueSourceAll (ok : Consistent p x) (m : Mapping p x t)
    (c : AllCovered x t) (w : Census p x t) :
    ∀ l b, Accessed l b → x.readsFrom (t.read l b) = t.write b :=
  uniqueSourceRouted ok m (route ok m.toControl c) w

theorem ordered (ok : Consistent p x) (m : Mapping p x t) (c : Covered x t) :
    ∀ l b, Needed l b → x.cause (t.write b) (t.read l b) := by
  intro l b need
  apply orderedAt ok m.toControl m.published l b need.1 (m.imported b)
  intro eq lo hi
  refine ⟨l, ?_, ok.programOrderCausal (m.metadata l b lo hi)⟩
  by_cases z : l = 0
  · exact z.symm ▸ m.guard
  · exact c eq l z ((need.2 lo hi).resolve_left z).1

theorem uniqueSource (ok : Consistent p x) (m : Mapping p x t)
    (c : Covered x t) (w : Census p x t) :
    ∀ l b, Needed l b → x.readsFrom (t.read l b) = t.write b :=
  fun l b h => ok.readsFromUnique (m.data l b h.1) (ordered ok m c l b h) (w l b h.1)

/-- Static PC identifies neither the poll iteration nor the active
subgroup. The extra hardware hypothesis relates only lanes in a single
dynamic issue of the same-address, same-width tail load. -/
structure Issue where
  pc : Lane → Nat
  epoch : Lane → Nat
  group : Lane → Nat

def Together (i : Issue) (l : Lane) : Prop :=
  i.pc l = i.pc 0 ∧ i.epoch l = i.epoch 0 ∧ i.group l = i.group 0

def BroadcastLaw (p : Program Nat A Nat) (x : Execution Nat Nat) (t : Ticket)
    (i : Issue) : Prop :=
  ∀ l, Together i l → p.address (t.poll l) = p.address (t.poll 0) →
    x.readValue (t.poll l) = x.readValue (t.poll 0)

theorem byIssue (m : Control p x t) (i : Issue) (law : BroadcastLaw p x t i)
    (together : t.batchFirst = t.q → ∀ l, Together i l) : AllCovered x t := by
  intro eq l _
  rw [law l (together eq l) (m.same l)]
  exact m.guard

/-- With independent subgroup issues, it is enough that a representative
of each subgroup crosses q. No comparison with the leader's value. -/
theorem byGroups (representative : Lane → Lane)
    (cross : t.batchFirst = t.q → ∀ l, t.q < x.readValue (t.poll (representative l)))
    (sameValue : t.batchFirst = t.q → ∀ l,
      x.readValue (t.poll l) = x.readValue (t.poll (representative l))) :
    AllCovered x t := by
  intro eq l _
  rw [sameValue eq l]
  exact cross eq l

#assert_proof_axioms acquired
#assert_proof_axioms orderedGenericRouted
#assert_proof_axioms orderedGeneric
#assert_proof_axioms orderedRouted
#assert_proof_axioms uniqueSourceRouted
#assert_proof_axioms route
#assert_proof_axioms routeJoined
#assert_proof_axioms orderedAll
#assert_proof_axioms uniqueSourceAll
#assert_proof_axioms ordered
#assert_proof_axioms uniqueSource
#assert_proof_axioms byIssue
#assert_proof_axioms byGroups

end N9.ReceiverLanes
