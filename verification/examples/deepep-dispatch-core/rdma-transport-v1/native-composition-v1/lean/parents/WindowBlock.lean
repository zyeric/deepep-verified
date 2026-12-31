import OneException

/-! Classify permanent effective stalls without assuming any scanner
reads. A stalled unjoined source really has an exhausted window, not
merely an available credit opportunity in some other column. -/
namespace Q1.Progress.Extra.Window

variable {a : Input} {q : Cut} {u : Run a} {n : Nat}

structure Base (u : Run a) : Prop where
  workers : u.Workers
  reads : Ordinary u
  transport : u.FairKind .transport
  copies : u.FairKind .copy

theorem Base.schedules (h : Base u) (k) : u.Schedules k := by
  intro site _
  cases kind : site.kind with
  | instruction => exact h.workers.scheduled site kind
  | transport => exact h.transport site kind
  | copy => exact h.copies site kind

def Direct (k : Work) := ∀ d, k.uses (.scan d) = false
def Silent (a : Input) (q : Cut) := ∀ k, Direct k → ¬ Ready a q k

theorem Base.silent (h : Base u) (flat : Plateau u n) : Silent a (u.cut n) := by
  intro k direct
  apply Local.off flat _ (h.schedules k)
  cases k with
  | pack s => exact h.reads.reserve s
  | send d s => exact h.reads.send d s
  | apply | deliver => trivial
  | issue d _ | exit d => have bad := direct d; simp [Work.uses] at bad
  | consume d r => exact h.reads.consume d r
  | forward d r | retire d r | post d r => exact h.reads.owner d r

structure Blocked (a : Input) (q : Cut) (d : D) (s : S) : Prop where
  unjoined : q.joined s = false
  gap : (q.link d s).issued + 4 < a.total d s
  full : (q.link d s).ready = (q.link d s).applied + 4
  arrived : (q.link d s).published = (q.link d s).sent
  returned : (q.link d s).applied = (q.link d s).issued
  low : (q.link d s).issued + 3 ≤ (q.link d s).published
  high : (q.link d s).published ≤ (q.link d s).issued + 4
  readers : ∀ r, (q.port d r).retired = false ∧
    (q.port d r).report s = (q.link d s).published
  active : Ready a q (.issue d s)

variable (v : Valid a q) (stop : Silent a q)
include v stop

theorem exhaust (s) (off : q.joined s = false) : ∃ d, Blocked a q d s := by
  have shortage : ∃ d, (q.link d s).ready < a.total d s ∧
      ¬ (q.link d s).ready < (q.link d s).applied + 4 := by
    apply Classical.byContradiction
    intro none
    exact stop (.pack s) (fun _ => rfl)
      ⟨off,fun d behind => Classical.byContradiction fun full => none ⟨d,behind,full⟩⟩
  obtain ⟨d,pending,tight⟩ := shortage
  have reserved := (v.links d s).reserved
  have bound := v.chain d 0 s
  have near : (q.link d s).ready < (q.link d s).sent + 2 :=
    Nat.lt_of_not_ge fun wide => stop (.send d s) (fun _ => rfl) ⟨by omega,.inl wide⟩
  have applied : ¬ (q.link d s).applied < (q.link d s).issued :=
    stop (.apply d s) (fun _ => rfl)
  have pub : ¬ (q.link d s).published < (q.link d s).sent :=
    stop (.deliver d s) (fun _ => rfl)
  have caught (r) : (q.port d r).report s = (q.link d s).published := by
    have room := ((v.owners d r).drain (stop (.consume d r) (fun _ => rfl))).2.1
    exact Nat.le_antisymm (v.inspected d r s) (Nat.le_of_not_gt fun lag =>
      stop (.forward d r) (fun _ => rfl) ⟨room,s,lag⟩)
  have waiting : (q.link d s).published < a.total d s := by omega
  exact ⟨d,off,by omega,by omega,by omega,by omega,by omega,by omega,
    fun r => ⟨(waitingLive v waiting).2 r,caught r⟩,waiting,by omega,caught⟩

theorem finishedInputs (joined : ∀ s, q.joined s = true) (d s) :
    (q.link d s).published = a.total d s := by
  have sent := (v.links d s).submitted
  have full := v.packed s (joined s) d
  have reached := (v.links d s).visible
  have no : ¬ (q.link d s).sent < (q.link d s).ready :=
    fun short => stop (.send d s) (fun _ => rfl) ⟨short,.inr full⟩
  have paid : ¬ (q.link d s).published < (q.link d s).sent :=
    stop (.deliver d s) (fun _ => rfl)
  omega

theorem failure (undone : ¬ Complete a q) :
    (∃ s d, Blocked a q d s) ∨
    ((∀ s, q.joined s = true) ∧ ∃ d, Ready a q (.exit d)) := by
  by_cases part : ∃ s, q.joined s = false
  · obtain ⟨s,h⟩ := part
    exact .inl ⟨s,exhaust v stop s h⟩
  have joined (s) : q.joined s = true := by
    cases h : q.joined s with
    | true => rfl
    | false => exact (part ⟨s,h⟩).elim
  refine .inr ⟨joined,?_⟩
  apply Classical.byContradiction
  intro no
  apply undone
  apply noStall v
  intro k
  have direct := stop k
  cases k with
  | issue d s =>
    exact fun h => Nat.ne_of_lt h.1 (finishedInputs v stop joined d s)
  | exit d => exact fun h => no ⟨d,h⟩
  | _ => exact direct (fun _ => rfl)

#assert_proof_axioms exhaust
#assert_proof_axioms finishedInputs
#assert_proof_axioms failure
end Q1.Progress.Extra.Window
