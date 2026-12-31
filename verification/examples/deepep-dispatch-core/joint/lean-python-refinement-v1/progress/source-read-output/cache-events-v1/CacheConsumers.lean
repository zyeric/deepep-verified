import CacheProof

namespace N9.Handoff.Cache.Fixed
open JointReceiver

-- The attachment does not get to pick another ticket list, supply a
-- capacity/credit proof, or choose the source's read values.
structure Raw (ts : List Ticket) (bytes : Nat) (input output : Nat → Packet)
    (needed : Nat → Nat → Prop) where
  E : Type
  A : Type
  memory : Cells ts E A bytes needed
  emitted : ∀ q b, memory.p.writeValue (memory.write q b) = input q.val b.val
  seen : ∀ (q : Fin ts.length) (b : Fin bytes), needed q.val b.val →
    output q.val b.val = memory.x.readValue (memory.read q b)

def Raw.attach {ts : List Ticket} {bytes n : Nat} {input output : Nat → Packet}
    {needed : Nat → Nat → Prop} (p : Raw ts bytes input output needed)
    (check : Check ts) (len : ts.length = n) : Hop n bytes input output needed :=
  ⟨ts,len,check,p.E,p.A,p.memory,p.emitted,p.seen⟩

def effective (xs : List Image) (r : Fin 8) (tags : Fin 2 → Nat → Packet) :=
  xs.filter (fun i => (word (tags i.source i.ordinal) 532).testBit r.val)

structure Capture (cached : Bool) (src : Source) (d : Fin 2) (r : Fin 8) (c : Fin 2) (l : Log) where
  tags : Fin 2 → Nat → Packet
  data : Fin 2 → Nat → Packet
  last : Nat → Packet
  metadata : ∀ s, Raw (l.domainTicks s) (extent cached) (encodeAt src (domain s d c)) (tags s)
    (fun _ b => 528 ≤ b ∧ b < 536)
  rdma : ∀ s, Raw (l.domainTicks s) (extent cached) (encodeAt src (domain s d c)) (data s)
    (fun q _ => (word (tags s q) 532).testBit r.val = true)
  nvl : Raw l.nvl (extent cached) (staging data (effective l.visits r tags)) last (fun _ _ => True)

variable {cached : Bool} {src : Source} {d : Fin 2} {r : Fin 8} {c : Fin 2} {l : Log}

def Capture.channel (p : Capture cached src d r c l) : Channel :=
  ⟨effective l.visits r p.tags,p.last⟩

theorem Capture.matches (p : Capture cached src d r c l) (h : Logged d r c l) :
    p.channel.history = l.visits.filter (keep r) := by
  apply List.filter_congr
  intro i m
  obtain ⟨atI,small⟩ := h.1.2.1 _ m
  let hop := (p.metadata i.source).attach (h.2.1 i.source).1 (h.2.1 i.source).2
  have valid := (List.getElem?_eq_some_iff.mp atI).choose
  have bound : 536 ≤ extent cached := by cases cached <;> decide
  have tag (b : Nat) (inside : 528 ≤ b ∧ b < 536) :
      p.tags i.source i.ordinal b = encode src i b := by
    rw [hop.delivers _ _ valid (by omega) inside,encodeAt,atI]
  unfold keep
  rw [← maskWord src i small]
  unfold word
  rw [tag 532 (by omega),tag (532+1) (by omega),tag (532+2) (by omega),tag (532+3) (by omega)]

def Capture.route (p : Capture cached src d r c l) (h : Logged d r c l) :
    Route cached src (domains d c) r p.channel where
  scans := l.visits
  perSource := h.1.1
  scanIndex := fun _ m => (h.1.2.1 _ m).1
  tags := p.tags
  captured := p.data
  metadata := fun s => (p.metadata s).attach (h.2.1 s).1 (h.2.1 s).2
  rdma := fun s => (p.rdma s).attach (h.2.1 s).1 (h.2.1 s).2
  times := fun _ => rfl
  maskFits := fun _ m => (h.1.2.1 _ m).2
  inspections := rfl
  nvl := p.nvl.attach h.2.2.1 (h.2.2.2.1.trans (congrArg List.length (p.matches h).symm))

def Raw.project {n bytes : Nat} {input output : Nat → Packet}
    {needed : Nat → Nat → Prop} (h : Hop n bytes input output needed) :
    Raw h.ticks bytes input output needed := ⟨h.E,h.A,h.memory,h.emitted,h.seen⟩

-- Every accepted log admits at least one such input without assuming
-- a particular hardware execution or a final observer.
def exampleCapture (h : Logged d r c l) (cached : Bool) (src : Source) :
    Capture cached src d r c l where
  tags := (witness h cached src).tags
  data := (witness h cached src).captured
  last := (model src d r c l).read
  metadata := fun s => Raw.project ((witness h cached src).metadata s)
  rdma := fun s => Raw.project ((witness h cached src).rdma s)
  nvl := by
    have ok : (model src d r c l).history =
        effective l.visits r (witness h cached src).tags := (witness h cached src).inspections
    rw [← ok]
    exact Raw.project (witness h cached src).nvl

#assert_proof_axioms exampleCapture

-- Same-stream and event observers only copy X and scales, even on the
-- initial launch. Only the full host read has the ordinary TopK suffix.
theorem projectedOutputs {logs : Fin 2 → Log} (h : ∀ i, Logged d r i (logs i))
    (p : ∀ i, Capture cached src d r i (logs i)) (rank : Nat)
    (host same event : Nat → Option Row) :
    let ops := combine cached rank (split d r) (fun i => (p i).channel)
    Output.Trace (view cached) ops host →
    Output.Trace .cached ops same → Output.Trace .cached ops event →
    (ops.map Prod.fst = (logs 0).rows ++ (logs 1).rows) ∧
    (ops.map Prod.fst).Nodup ∧
    ∀ j, host j = (flat (split d r))[j]?.map (fun img => Output.crop (view cached) (expected src rank img)) ∧
      same j = (host j).map (Output.crop .cached) ∧ event j = same j := by
  intro ops a b e
  let path := fun i => (p i).route (h i)
  obtain ⟨uniq,full⟩ := system rank path host a
  have valid : Output.Valid .cached ops := by intro bad; contradiction
  have initial : Output.Valid (view cached) ops := by
    intro all j v mem
    obtain ⟨img,_,rfl⟩ := (stored (fun i => (path i).input) rank j v).mp mem
    cases cached with
    | true => contradiction
    | false => rw [ordinary]; exact Output.expectedFits _ _ _
  refine ⟨?_,uniq,fun j => ⟨full j,?_,?_⟩⟩
  · unfold ops combine
    rw [List.map_append,measured (h 0) (path 0) rfl,measured (h 1) (path 1) rfl]
  · rw [Output.observe ⟨b,valid⟩ uniq,Output.observe ⟨a,initial⟩ uniq]
    cases x : ops.reverse.lookup j with
    | none => rfl
    | some row =>
      cases cached <;> simp [Output.crop,view]
      funext i
      split <;> rfl
  · rw [Output.observe ⟨e,valid⟩ uniq,Output.observe ⟨b,valid⟩ uniq]

#assert_proof_axioms projectedOutputs
end N9.Handoff.Cache.Fixed
