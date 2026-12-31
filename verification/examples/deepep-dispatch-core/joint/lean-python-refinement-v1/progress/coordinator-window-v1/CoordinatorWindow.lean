import Window
import RouteConservation

namespace N9.CoordinatorWindow
open N9.ForwarderBatch Projected
open N9.Batching (Ring Policy)
open CommVerify

/-- The counters are absolute ordinals. Index order is destination, source.
Issued is the saved coordinator register. Applied is the sender's word.
Published counts records made available, not outstanding tail messages. -/
structure Link where
  packed : Nat
  published : Nat
  issued : Nat
  applied : Nat
  deriving DecidableEq, Repr

structure Cut where
  links : Fin 2 → Source → Link
  reports : Fin 2 → Reader → Source → Nat
  retired : Fin 2 → Reader → Bool
  exited : Fin 2 → Bool
  windows : Fin 2 → Reader → Ring

abbrev Policies := Fin 2 → Reader → Policy

/-- The endpoint part of the interface. No assumption says a queue makes progress. -/
structure Bounds (p : Policies) (q : Cut) : Prop where
  valid : ∀ d r, (p d r).valid
  length : ∀ d r, (p d r).total = rows r
  history : ∀ d r, Reachable (Batching.Step (p d r)) Batching.empty (q.windows d r)
  posted : ∀ d s, (q.links d s).applied ≤ (q.links d s).issued
  reserved : ∀ d s, (q.links d s).packed ≤ (q.links d s).applied + 4
  ready : ∀ d s, (q.links d s).published ≤ (q.links d s).packed
  total : ∀ d s, (q.links d s).packed ≤ 8
  returned : ∀ d r s, (q.links d s).issued ≤ q.reports d r s
  inspected : ∀ d r s, q.reports d r s ≤ (q.links d s).published
  stopped : ∀ d, q.exited d = true → ∀ r, q.retired d r = true

structure Valid (p : Policies) (q : Cut) : Prop extends Bounds p q where
  retiredAt : ∀ d r, q.retired d r = true →
    (q.windows d r).tail = rows r ∧ ∀ s, q.reports d r s = 8

/-- Supply real local input programs at one common observation cut. Each
history is local. Consistency of the joint projection is external. -/
def Mapped (q : Cut) : Prop :=
  ∀ d r, ∃ owner frames, Run (inputs d r) owner frames ∧
    q.retired d r = owner.retiredBit ∧ q.reports d r = owner.reportValue ∧
    (q.windows d r).tail = owner.nvlPublished

variable {p : Policies} {q : Cut}

theorem fromOwners (bounds : Bounds p q) (mapped : Mapped q) : Valid p q := by
  refine ⟨bounds,?_⟩
  intro d r ended
  obtain ⟨s,frames,run,flag,report,tail⟩ := mapped d r
  rw [flag] at ended
  have done := retiredTail run ((reached_invariant run.reachable).retired.mp ended)
  rwa [tail,report]

/-- A fresh load *offer* at a stable cut. Origin, epoch and times are
intentionally dummy. Only the source arithmetic and warp vote are used. -/
def sample (q : Cut) (d : Fin 2) (l : WarpLane) (r : Reader) : Visit :=
  let s := laneSource l
  let row := activeOwner d r
  ⟨⟨0,0,row,q.retired d r,none⟩,
    if q.retired d r then none else some ⟨0,0,row.report s,q.reports d r s,none⟩⟩

def seed (q : Cut) (d : Fin 2) : Scan d :=
  ⟨0,0,0,0,sample q d,fun l => (q.links d (laneSource l)).issued,
    false,fun _ => false,fun _ => 0,fun _ => none⟩

def offer (q : Cut) (d : Fin 2) : Scan d :=
  {seed q d with exitVote := (seed q d).allEmpty}

theorem voteEmpty (d : Fin 2) (allRetired : ∀ r, q.retired d r = true) :
    (offer q d).exitVote = true := by
  apply List.all_eq_true.mpr
  intro lane _
  have h : (seed q d).values lane = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m member
    obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp member
    simp [seed,sample,Visit.contribution,allRetired] at ok
  simp [Scan.minimum,h]

/-- With an unfinished column, *all eight* owners must still be live.
Otherwise a retired row would have already consumed all eight records. -/
theorem freshCredit (v : Valid p q) (d s : Fin 2)
    (openCol : (q.links d s).published < 8)
    (caught : ∀ r, q.reports d r s = (q.links d s).published)
    (enough : (q.links d s).issued+2 ≤ (q.links d s).published) :
    q.exited d = false ∧ (offer q d).exitVote = false ∧
    ∃ op, (offer q d).expectedAdd (activeLane s) = some op ∧
      op.word = headWord d s ∧ op.oldHead = (q.links d s).issued ∧
      op.delta = (q.links d s).published - (q.links d s).issued ∧
      op.newHead = (q.links d s).published := by
  have live (r : Reader) : q.retired d r = false := by
    cases e : q.retired d r
    · rfl
    · have := (v.retiredAt d r e).2 s
      rw [caught] at this; omega
  have running : q.exited d = false := by
    cases e : q.exited d
    · rfl
    · have := v.stopped d e 0
      rw [live] at this; contradiction
  have exactRow (r : Reader) :
      ((seed q d).visits (activeLane s) r).contribution = some (q.links d s).published := by
    simp [seed,sample,Visit.contribution,live,caught]
  have min : (seed q d).minimum (activeLane s) = some (q.links d s).published := by
    apply List.min?_eq_some_iff.mpr
    refine ⟨List.mem_filterMap.mpr ⟨0,List.mem_finRange _,exactRow 0⟩,?_⟩
    intro j mem
    obtain ⟨r,_,eq⟩ := List.mem_filterMap.mp mem
    rw [exactRow] at eq
    exact Nat.le_of_eq (Option.some.inj eq)
  have vote : (offer q d).exitVote = false := by
    cases e : (seed q d).allEmpty with
    | false => exact e
    | true =>
      have bad := List.all_eq_true.mp e (activeLane s) (List.mem_finRange _)
      rw [min] at bad
      contradiction
  have m : (offer q d).minimum (activeLane s) = some (q.links d s).published := min
  have old : (offer q d).oldHead (activeLane s) = (q.links d s).issued := by
    simp [offer,seed]
  have go : (offer q d).enabled (activeLane s) = true := by
    have active : (activeLane s).val < 2 := s.isLt
    simp [Scan.enabled,m,vote,old,rdmaChunk,enough,active]
  refine ⟨running,vote,?_⟩
  simp [Scan.expectedAdd,go,m,old]

inductive Actor
  | pack (s : Source)
  | publish (d s : Fin 2)
  | forward (d : Fin 2) (r : Reader)
  | retire (d : Fin 2) (r : Reader)
  | consume (d : Fin 2) (r : Reader)
  | issue (d s : Fin 2)
  | apply (d s : Fin 2)
  | exit (d : Fin 2)

/-- Sufficient service guards. The packer asks for room in *every*
unfinished destination, so it need not assume independent per-lane
packing of a token addressed to both destinations. -/
def Ready (q : Cut) : Actor → Prop
  | .pack s => (∃ d, (q.links d s).packed < 8) ∧
      ∀ d, (q.links d s).packed < 8 →
        (q.links d s).packed < (q.links d s).applied + 4
  | .publish d s => (q.links d s).published < (q.links d s).packed ∧
      ((q.links d s).published + 2 ≤ (q.links d s).packed ∨ (q.links d s).packed = 8)
  | .forward d r => (q.windows d r).tail + 2 ≤ 4 + (q.windows d r).head ∧
      ∃ s, q.reports d r s < (q.links d s).published
  | .retire d r => q.retired d r = false ∧ ∀ s, q.reports d r s = 8
  | .consume d r => (q.windows d r).done < (q.windows d r).tail
  | .issue d s => q.exited d = false ∧ ((offer q d).expectedAdd (activeLane s)).isSome = true
  | .apply d s => (q.links d s).applied < (q.links d s).issued
  | .exit d => q.exited d = false ∧ (offer q d).exitVote = true

/-- Completion does not require a final return up to eight. The
coordinator can see only retired owners after its last useful issue. -/
structure Complete (q : Cut) : Prop where
  links : ∀ d s, (q.links d s).packed = 8 ∧ (q.links d s).published = 8 ∧
    (q.links d s).applied = (q.links d s).issued ∧ 4 ≤ (q.links d s).applied
  reports : ∀ d r s, q.reports d r s = 8
  retired : ∀ d r, q.retired d r = true
  exited : ∀ d, q.exited d = true
  windows : ∀ d r, (q.windows d r).tail = rows r ∧
    (q.windows d r).done = rows r ∧ (q.windows d r).head = rows r

/-- At a silent cut, every report is caught up. The reserve check
still applies to an owner which forwards *no* records. -/
theorem caughtUp (v : Valid p q) (idle : ∀ a, ¬ Ready q a) (d : Fin 2) (r : Reader) :
    (q.windows d r).done = (q.windows d r).tail ∧
    ∀ s, q.reports d r s = (q.links d s).published := by
  have w := Batching.reachable (v.valid d r) (v.history d r)
  have done := Nat.le_antisymm w.observed (Nat.le_of_not_gt (idle (.consume d r)))
  have room : (q.windows d r).tail + 2 ≤ 4 + (q.windows d r).head := by
    have := w.lag
    have := (v.valid d r).2
    omega
  exact ⟨done, fun s => Nat.le_antisymm (v.inspected d r s)
    (Nat.le_of_not_gt fun h => idle (.forward d r) ⟨room,s,h⟩)⟩

theorem packRoom (v : Valid p q) (idle : ∀ a, ¬ Ready q a) (d s : Fin 2)
    (pending : (q.links d s).packed < 8) :
    (q.links d s).packed < (q.links d s).applied + 4 := by
  have sent := v.ready d s
  have landed := Nat.le_of_not_gt (show ¬ (q.links d s).applied < (q.links d s).issued
    from idle (.apply d s))
  have near : (q.links d s).packed < (q.links d s).published + 2 :=
    Nat.lt_of_not_ge fun advance => idle (.publish d s) ⟨by omega,.inl advance⟩
  apply Nat.lt_of_not_ge
  intro full
  obtain ⟨running,_,op,issued,_⟩ := freshCredit v d s (by omega)
    (fun r => (caughtUp v idle d r).2 s) (by omega)
  exact idle (.issue d s) ⟨running,by rw [issued]; rfl⟩

theorem noStall (v : Valid p q) (idle : ∀ a, ¬ Ready q a) : Complete q := by
  have full (d s : Fin 2) : (q.links d s).packed = 8 :=
    Nat.le_antisymm (v.total d s) (Nat.le_of_not_gt fun missing =>
      idle (.pack s) ⟨⟨d,missing⟩,fun i => packRoom v idle i s⟩)
  have sent (d s : Fin 2) : (q.links d s).published = 8 := by
    have lower := Nat.le_of_not_gt (show ¬ (q.links d s).published < (q.links d s).packed
      from fun behind => idle (.publish d s) ⟨behind,.inr (full d s)⟩)
    exact (Nat.le_antisymm (v.ready d s) lower).trans (full d s)
  have reported (d r s) := ((caughtUp v idle d r).2 s).trans (sent d s)
  have retired (d r) : q.retired d r = true := by
    cases h : q.retired d r
    · exact (idle (.retire d r) ⟨h,reported d r⟩).elim
    · rfl
  refine ⟨?_,reported,retired,?_,?_⟩
  · intro d s
    have := v.reserved d s
    have := full d s
    exact ⟨full d s,sent d s,Nat.le_antisymm (v.posted d s)
      (Nat.le_of_not_gt (idle (.apply d s))),by omega⟩
  · intro d
    cases h : q.exited d
    · exact (idle (.exit d) ⟨h,voteEmpty d (retired d)⟩).elim
    · rfl
  · intro d r
    have tail := (v.retiredAt d r (retired d r)).1
    have done := (caughtUp v idle d r).1.trans tail
    have finish := Batching.reclaimed (v.valid d r) (v.history d r)
      (done.trans (v.length d r).symm)
    exact ⟨tail,done,finish.1.trans (v.length d r)⟩

#assert_proof_axioms fromOwners
#assert_proof_axioms freshCredit
#assert_proof_axioms noStall
end N9.CoordinatorWindow
