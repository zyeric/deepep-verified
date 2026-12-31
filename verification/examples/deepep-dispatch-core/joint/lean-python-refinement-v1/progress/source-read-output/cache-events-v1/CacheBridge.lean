import CachePlacement
import CacheLife
import OutputJoin

namespace N9.Handoff.Cache
open JointReceiver

/-- Attach a producer encoding to a projection of effective reads. The
capture at either end belongs to its own event, with no value equality
assumed between the two events. -/
structure Hop (n bytes : Nat) (input output : Nat → Packet) (need : Nat → Nat → Prop) where
  ticks : List Ticket
  count : ticks.length = n
  control : Check ticks
  E : Type
  A : Type
  memory : Cells ticks E A bytes need
  emitted : ∀ q b, memory.p.writeValue (memory.write q b) = input q.val b.val
  seen : ∀ (q : Fin ticks.length) (b : Fin bytes), need q.val b.val → output q.val b.val = memory.x.readValue (memory.read q b)

theorem Hop.delivers {n bytes} {input output : Nat → Packet} {need : Nat → Nat → Prop}
    (h : Hop n bytes input output need)
    (q b : Nat) (live : q < n) (inside : b < bytes) (active : need q b) : output q b = input q b := by
  let i : Fin h.ticks.length := ⟨q,h.count.symm ▸ live⟩
  let j : Fin bytes := ⟨b,inside⟩
  exact (h.seen i j active).trans ((source h.control h.memory i j active).2.trans (h.emitted i j))

abbrev Links := Fin 2 → List Image
def keep (r : Fin 8) (i : Image) := i.mask.testBit r.val
def targets (links : Links) (r : Fin 8) : Want := fun s => (links s).filter (keep r)

def encodeAt (src : Source) (xs : List Image) (q : Nat) : Packet :=
  match xs[q]? with
  | some img => encode src img
  | none => fun _ => 0

def staging (captured : Fin 2 → Nat → Packet) (xs : List Image) (q : Nat) : Packet :=
  match xs[q]? with
  | some img => captured img.source img.ordinal
  | none => fun _ => 0

-- The two RDMA inputs are per reader; different forwarding warps may
-- visit the domains in different orders and sample different credits.
structure Route (cached : Bool) (src : Source) (links : Links) (r : Fin 8) (a : Channel) where
  scans : List Image
  perSource : ∀ s, fromSource s scans = links s
  scanIndex : ∀ i ∈ scans, (links i.source)[i.ordinal]? = some i
  tags : Fin 2 → Nat → Packet
  captured : Fin 2 → Nat → Packet
  metadata : ∀ s, Hop (links s).length (extent cached) (encodeAt src (links s)) (tags s)
    (fun _ b => 528 ≤ b ∧ b < 536)
  rdma : ∀ s, Hop (links s).length (extent cached) (encodeAt src (links s)) (captured s)
    (fun q _ => (word (tags s q) 532).testBit r.val = true)
  times : ∀ s, (metadata s).ticks = (rdma s).ticks
  -- The tested bit comes from the captured SourceMeta, not a host routing table.
  maskFits : ∀ i ∈ scans, i.mask < 4294967296
  inspections : a.history = scans.filter (fun i =>
    (word (tags i.source i.ordinal) 532).testBit r.val)
  nvl : Hop a.history.length (extent cached) (staging captured a.history) a.read (fun _ _ => True)

theorem maskWord (src : Source) (img : Image) (small : img.mask < 4294967296) :
    word (encode src img) 532 = img.mask := by
  exact unpack img.mask small

variable {cached : Bool} {src : Source} {links : Links} {r : Fin 8} {a : Channel}

theorem Route.meta (h : Route cached src links r a) (i : Image) (m : i ∈ h.scans)
    (b : Nat) (inside : 528 ≤ b ∧ b < 536) :
    h.tags i.source i.ordinal b = encode src i b := by
  have id := h.scanIndex i m
  have bound : 536 ≤ extent cached := by unfold extent; split <;> omega
  rw [(h.metadata i.source).delivers _ _ (List.getElem?_eq_some_iff.mp id).choose (by omega) inside,
    encodeAt,id]

theorem Route.filtered (h : Route cached src links r a) :
    a.history = h.scans.filter (keep r) := by
  rw [h.inspections]
  apply List.filter_congr
  intro i m
  have p := h.meta i m
  have bound : 536 ≤ extent cached := by unfold extent; split <;> omega
  unfold keep
  have eq : word (h.tags i.source i.ordinal) 532 = i.mask := by
    rw [← maskWord src i (h.maskFits i m)]
    unfold word
    rw [p 532 (by omega),p (532+1) (by omega),p (532+2) (by omega),p (532+3) (by omega)]
  rw [eq]

theorem Route.input (h : Route cached src links r a) : Input cached src (targets links r) a := by
  constructor
  · intro s
    rw [h.filtered,targets,← h.perSource]
    simp [fromSource,List.filter_filter,Bool.and_comm]
  · intro q img hit b inside
    have member := List.mem_of_getElem? hit
    rw [h.inspections] at member
    rw [h.nvl.delivers _ _ (List.getElem?_eq_some_iff.mp hit).choose inside trivial,staging,hit]
    obtain ⟨scanned,taken⟩ := List.mem_filter.mp member
    have id := h.scanIndex img scanned
    change h.captured img.source img.ordinal b = _
    rw [(h.rdma img.source).delivers _ _ (List.getElem?_eq_some_iff.mp id).choose inside taken,
      encodeAt,id]

def view (cache : Bool) : Output.View := if cache then .cached else .all

theorem system {lines : Fin 2 → Links} {streams : Fin 2 → Channel} (rank : Nat)
    (path : ∀ c, Route cached src (lines c) r (streams c))
    (out : Nat → Option Row)
    (trace : Output.Trace (view cached)
      (combine cached rank (fun c => targets (lines c) r) streams) out) :
    let w := fun c => targets (lines c) r
    ((combine cached rank w streams).map Prod.fst).Nodup ∧
    ∀ j, out j = (flat w)[j]?.map (fun img => Output.crop (view cached) (expected src rank img)) := by
  let w := fun c => targets (lines c) r
  have ok (c) : Input cached src (w c) (streams c) := (path c).input
  have distinct := unique ok rank
  have valid : Output.Valid (view cached) (combine cached rank w streams) := by
    intro all j v mem
    obtain ⟨img,_,rfl⟩ := (stored ok rank j v).mp mem
    cases cached with
    | true => contradiction
    | false => rw [ordinary]; exact Output.expectedFits _ _ _
  refine ⟨distinct,fun j => ?_⟩
  rw [Output.observe ⟨trace,valid⟩ distinct,lookup ok]
  cases (flat w)[j]? with
  | none => rfl
  | some img =>
    cases cached with
    | false => simp [ordinary]
    | true =>
      change some (Output.crop .cached (spec true src rank img)) =
        some (Output.crop .cached (expected src rank img))
      simp only [Output.crop, Option.some.injEq, Row.mk.injEq, and_true]
      try congr 1
      funext i
      split
      · rename_i hi
        rw [payload _ _ _ _ _ hi]
        simp [expected,hi]
      · rfl

#assert_proof_axioms system
end N9.Handoff.Cache
