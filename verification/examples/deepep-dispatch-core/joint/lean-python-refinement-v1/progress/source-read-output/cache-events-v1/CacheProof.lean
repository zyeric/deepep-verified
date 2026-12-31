import CacheWitness
import CacheReplay
import CacheFixture

namespace N9.Handoff.Cache.Fixed
open JointReceiver

structure Log where
  visits : List Image
  rows : List Nat
  zero : List Ticket
  one : List Ticket
  nvl : List Ticket
  batches : List Sample

def Log.domainTicks (log : Log) (s : Fin 2) := if s = 0 then log.zero else log.one

def Logged (d : Fin 2) (r : Fin 8) (c : Fin 2) (l : Log) : Prop :=
  Scan d r c l.visits l.rows ∧
  (∀ s, Check (l.domainTicks s) ∧ (l.domainTicks s).length = (domain s d c).length) ∧
  Check l.nvl ∧ l.nvl.length = (l.visits.filter (keep r)).length ∧
  pass l.nvl.length l.batches = true

instance (d : Fin 2) (r : Fin 8) (c : Fin 2) (l : Log) : Decidable (Logged d r c l) := by
  unfold Logged; infer_instance

def domains (d c : Fin 2) : Links := fun s => domain s d c

def model (src : Source) (d : Fin 2) (r : Fin 8) (c : Fin 2) (l : Log) : Channel :=
  let xs := l.visits.filter (keep r)
  ⟨xs,staging (fun s => encodeAt src (domain s d c)) xs⟩

variable {d : Fin 2} {r : Fin 8} {c : Fin 2} {l : Log}

def witness (h : Logged d r c l) (cached : Bool) (src : Source) :
    Route cached src (domains d c) r (model src d r c l) where
  scans := l.visits
  perSource := h.1.1
  scanIndex := fun _ m => (h.1.2.1 _ m).1
  maskFits := fun _ m => (h.1.2.1 _ m).2
  tags := fun s => encodeAt src (domain s d c)
  captured := fun s => encodeAt src (domain s d c)
  metadata := fun s => { Witness.serial (h.2.1 s).1 _ (encodeAt src (domain s d c))
    (fun _ b => 528 ≤ b ∧ b < 536) with count := (h.2.1 s).2 }
  rdma := fun s => { Witness.serial (h.2.1 s).1 _ (encodeAt src (domain s d c))
    (fun q _ => (word (encodeAt src (domain s d c) q) 532).testBit r.val = true)
    with count := (h.2.1 s).2 }
  times := fun _ => rfl
  inspections := by
    apply List.filter_congr
    intro i m
    obtain ⟨atI,small⟩ := h.1.2.1 _ m
    simp [encodeAt,atI,maskWord src i small,keep]
  nvl := { Witness.serial h.2.2.1 _ (model src d r c l).read (fun _ _ => True)
    with count := h.2.2.2.1 }

-- Link the actual receiver's per-ticket row log to the positional stores
-- in the byte proof. This holds for any compatible memory realization.
theorem measured {cached : Bool} {src : Source} {a : Channel}
    (h : Logged d r c l) (p : Route cached src (domains d c) r a) (same : p.scans = l.visits)
    (rank : Nat) :
    (stores cached rank (split d r) c a).map Prod.fst = l.rows := by
  have dec : decoded a = a.history := by
    apply List.ext_getElem?
    intro q
    rw [decoded,List.getElem?_mapIdx]
    cases hit : a.history[q]? with
    | none => rfl
    | some img =>
      have m := p.input.reads _ _ hit
      have bound : 536 ≤ extent cached := by unfold extent; split <;> omega
      have tag : word (a.read q) 528 = img.source.val := by
        rw [← sourceTag src img]
        unfold word
        rw [m 528 (by omega),m (528+1) (by omega),m (528+2) (by omega),m (528+3) (by omega)]
      simp [tag,Nat.mod_eq_of_lt img.source.isLt]
  rw [keys,log,dec,p.filtered,same]
  exact h.1.2.2

-- Both channels, even if a whole segment is empty, share one global
-- arrangement. The rows are observations, never inputs to address generation.
theorem endpoints {logs : Fin 2 → Log} (evidence : ∀ i, Logged d r i (logs i))
    (cached : Bool) (src : Source) :
    let streams := fun i => model src d r i (logs i)
    let rank := Fixture.destinationRank d r
    let ops := combine cached rank (split d r) streams
    (ops.map Prod.fst = (logs 0).rows ++ (logs 1).rows) ∧
    (ops.map Prod.fst).Nodup ∧
    ∀ (out : Nat → Option Row), Output.Trace (view cached) ops out →
      ∀ j, out j = (flat (split d r))[j]?.map (fun img =>
        Output.crop (view cached) (expected src rank img)) := by
  let p := fun c => witness (evidence c) cached src
  refine ⟨?_,unique (fun c => (p c).input) _,?_⟩
  · rw [combine,List.map_append,measured (evidence 0) (p 0) rfl,measured (evidence 1) (p 1) rfl]
  · intro out trace
    exact (system _ p out trace).2

#assert_proof_axioms endpoints
#assert_proof_axioms measured
end N9.Handoff.Cache.Fixed
