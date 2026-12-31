import F2Ledger
import CommVerify.RingCredit

namespace ForwardCredit
open CommVerify CommVerify.Readers CommVerify.Readers.Reuse
open N9.ForwarderBatch (Inputs Source Event)

abbrev Warp := Fin 7

/-- None denotes the initialized zero. A cached admission retains both
the exact credit application and the original polling occurrence. -/
structure Payment where
  amount : Nat := 0
  appliedAt : Option Nat := none
  deriving DecidableEq, Repr

structure Sample where
  payment : Payment := {}
  readAt : Option Nat := none
  deriving DecidableEq, Repr

structure State (n : Nat) where
  lane : Fin n → N9.ForwarderBatch.State
  book : History.State n := {}
  now : Nat := 0
  installed : Nat → Bool := fun _ => false
  ready : Nat := 0
  published : Nat := 0
  applied : Nat := 0
  arrivals : List Payment := [{}]
  cache : Warp → Sample := fun _ => {}

variable {n : Nat}

def initial (g : Spec n) : State n :=
  { lane := fun r => N9.ForwarderBatch.initial (g.lane r) }

def State.atRow (s : State n) (g : Spec n) (r : Fin n) := view g.key.source (s.lane r)

def State.issued (s : State n) := s.book.cell.head

def State.observed (s : State n) (w : Warp) := (s.cache w).payment.amount

def State.forward (s : State n) (g : Spec n) (r : Fin n) (u : N9.ForwarderBatch.State) : State n :=
  {s with
    lane := Completion.bind s.lane r u
    now := s.now + 1
    book := update s.book r s.now (delta (s.atRow g r) (view g.key.source u))}

def State.arrive (s : State n) (i : History.Issue n) : State n :=
  let k := s.applied + (i.post.head - i.pre.head)
  {s with now := s.now+1, applied := k, arrivals := ⟨k,some s.now⟩ :: s.arrivals}

inductive Action (n : Nat) where
  | reader (r : Fin n) (e : Event)
  | coord (p : Poll n)
  | applyCredit (i : History.Issue n)
  | observe (w : Warp) (p : Payment)
  | land (w : Warp) (ticket : Nat)
  | advance
  | post (tail : Nat)
  | idle

/-- One source/domain/channel, within one call/allocation. The other
column may interleave on each local loop. Only this column's polls are
supplied here. Landing abstracts the authorized installation, not a
proof of matching sender, NIC or payload behavior. -/
inductive Step (g : Spec n) : State n → Action n → State n → Prop
  | reader {s : State n} {r e u}
      (edge : N9.ForwarderBatch.Step (g.lane r) (s.lane r) e u)
      (supply : Supplied g.key.source s.published e) :
      Step g s (.reader r e) (s.forward g r u)
  | coord {s : State n} {p t} (step : Scan g s.book s.now p t) :
      Step g s (.coord p) {s with book := t, now := s.now + 1}
  | applyCredit {s : State n} {i}
      (sent : i ∈ s.book.issues) (fifo : i.pre.head = s.applied) :
      Step g s (.applyCredit i) (s.arrive i)
  | observe {s : State n} {w p} (origin : p ∈ s.arrivals) :
      Step g s (.observe w p) {s with
        cache := Completion.bind s.cache w ⟨p,some s.now⟩
        now := s.now+1}
  | land {s : State n} {w i} (inRange : i < g.count) (fresh : s.installed i = false)
      (room : i - s.observed w < g.cap) :
      Step g s (.land w i) {s with installed := Completion.bind s.installed i true, now := s.now+1}
  | advance {s : State n} (full : s.installed s.ready = true) :
      Step g s .advance {s with ready := s.ready+1, now := s.now+1}
  | post {s : State n} {k} (advance : s.published ≤ k) (available : k ≤ s.ready) :
      Step g s (.post k) {s with published := k, now := s.now+1}
  | idle {s : State n} : Step g s .idle {s with now := s.now+1}

abbrev Run (g : Spec n) := Trace (Step g) (initial g)
abbrev Reached (g : Spec n) := Reachable (fun a b => ∃ op, Step g a op b) (initial g)
abbrev Frame (n : Nat) := CommVerify.Readers.Reuse.Frame (State n) (Action n)

structure Invariant (g : Spec n) (s : State n) : Prop where
  localRun : ∀ r, N9.ForwarderBatch.Reached (g.lane r) (s.lane r)
  supply : ∀ r, InWindow g.key.source s.published (s.lane r)
  aligned : ∀ r, Match s.book r (s.atRow g r)
  sound : Sound g s.book
  saved : ∀ i ∈ s.book.issues, i.post.head ≤ s.issued
  delivering : s.applied ≤ s.issued
  arrived : ∀ p ∈ s.arrivals, p.amount ≤ s.applied
  cached : ∀ w, s.observed w ≤ s.applied
  physical : ∀ i, s.installed i = true → i < g.count ∧ i < s.applied + g.cap
  continuous : ∀ i, i < s.ready → s.installed i = true
  posted : s.published ≤ s.ready
  total : s.ready ≤ g.count
  capacity : s.ready ≤ s.applied + g.cap

variable {g : Spec n} {s t : State n} {op : Action n}

theorem start (g : Spec n) : Invariant g (initial g) := by
  refine ⟨fun _ => .initial,fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩,
    fun _ => ⟨rfl,rfl,rfl⟩,Credit.sound_initial _,?_,Nat.le_refl _,?_,
    fun _ => Nat.le_refl _,?_,?_,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
  all_goals simp [initial]

theorem Invariant.bounds (inv : Invariant g s) (r : Fin n) :
    s.applied ≤ s.issued ∧ s.issued ≤ (s.atRow g r).reported ∧
    (s.atRow g r).reported ≤ (s.atRow g r).safe ∧
    (s.atRow g r).safe ≤ (s.atRow g r).inspected ∧
    (s.atRow g r).inspected ≤ s.published ∧ s.published ≤ s.ready ∧
    s.ready ≤ g.count ∧ s.ready ≤ s.applied + g.cap := by
  obtain ⟨lo,mid,high⟩ := localBounds (inv.localRun r) (inv.supply r)
  exact ⟨inv.delivering,(inv.aligned r).report ▸ inv.sound.headBound r,
    lo,mid,high,inv.posted,inv.total,inv.capacity⟩

theorem Invariant.row {r : Fin n} {e : Event} {u : N9.ForwarderBatch.State}
    (inv : Invariant g s) (valid : Valid g)
    (edge : N9.ForwarderBatch.Step (g.lane r) (s.lane r) e u)
    (load : Supplied g.key.source s.published e) :
    let t := s.forward g r u
    Match t.book r (view g.key.source u) ∧ Sound g t.book ∧
    ∀ f, Timed f s.now ((delta (s.atRow g r) (view g.key.source u)).action r) →
      HStep g f s.book ((delta (s.atRow g r) (view g.key.source u)).action r) t.book := by
  have row := inv.localRun r
  have lim := localBounds (row.step ⟨_,edge⟩) (window_step row edge (inv.supply r) load)
  exact readerUpdate valid (project (valid.well r) row edge _) (inv.aligned r)
    inv.sound (inv.bounds r).2.2.1 (Nat.le_trans lim.2.1
      (Nat.le_trans lim.2.2 (Nat.le_trans inv.posted inv.total))) _

theorem preserve (valid : Valid g) (step : Step g s op t) (inv : Invariant g s) :
    Invariant g t := by
  cases step with
  | @reader r e u edge load =>
    obtain ⟨aligned,sound,_⟩ := inv.row valid edge load
    have fixed :
        (s.forward g r u).book.issues = s.book.issues ∧ (s.forward g r u).issued = s.issued := by
      unfold State.issued State.forward
      cases delta (s.atRow g r) (view g.key.source u) <;> exact ⟨rfl,rfl⟩
    refine { inv with
      localRun := ?_, supply := ?_, aligned := ?_, sound := sound,
      saved := ?_, delivering := ?_ }
    · intro j
      by_cases eq : j = r
      · subst j
        simpa [State.forward] using (inv.localRun r).step ⟨_,edge⟩
      · simpa [State.forward,eq] using inv.localRun j
    · intro j
      by_cases eq : j = r
      · subst j
        simpa [State.forward] using window_step (inv.localRun r) edge (inv.supply r) load
      · simpa [State.forward,eq] using inv.supply j
    · intro j
      by_cases eq : j = r
      · subst j
        simpa [State.atRow,State.forward] using aligned
      · have same : (s.forward g r u).atRow g j = s.atRow g j := by
          simp [State.atRow,State.forward,eq]
        rw [same]
        exact other (inv.aligned j) eq
    · rw [fixed.1,fixed.2]
      exact inv.saved
    · rw [fixed.2]
      exact inv.delivering
  | @coord p next edge =>
    obtain ⟨sound,mono,report,retired,done,saved⟩ := scan_update valid edge inv.sound
    refine { inv with
      aligned := ?_, sound := sound, saved := ?_,
      delivering := Nat.le_trans inv.delivering mono }
    · intro j
      have h := inv.aligned j
      exact ⟨(congrFun report j).trans h.report, (congrFun done j).trans h.done,
        (congrFun retired j).trans h.retired⟩
    · intro i mem
      rcases saved i mem with new|old
      · exact new
      exact Nat.le_trans (inv.saved i old) mono
  | @applyCredit i sent fifo =>
    have paid := inv.saved i sent
    have inc : s.applied ≤ (s.arrive i).applied := Nat.le_add_right _ _
    refine { inv with
      delivering := ?_, arrived := ?_, cached := ?_, physical := ?_,
      capacity := Nat.le_trans inv.capacity (Nat.add_le_add_right inc _) }
    · change s.applied + (i.post.head-i.pre.head) ≤ s.issued
      have := inv.delivering
      omega
    · intro p mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact Nat.le_refl _
      exact Nat.le_trans (inv.arrived _ old) inc
    · exact fun w => Nat.le_trans (inv.cached w) inc
    · intro k hk
      obtain ⟨lt,bound⟩ := inv.physical k hk
      exact ⟨lt,Nat.lt_of_lt_of_le bound (Nat.add_le_add_right inc _)⟩
  | @observe w p origin =>
    refine {inv with
      cached := ?_}
    intro j
    by_cases eq : j = w
    · subst j
      simpa [State.observed] using inv.arrived _ origin
    · simpa [State.observed,eq] using inv.cached j
  | @land w i range _ room =>
    refine {inv with
      physical := ?_, continuous := ?_}
    · intro j hj
      by_cases eq : j = i
      · subst j
        refine ⟨range,?_⟩
        change i < s.applied + g.cap
        have := inv.cached w
        omega
      · exact inv.physical j (by simpa [eq] using hj)
    · intro j lt
      by_cases eq : j = i
      · simp [eq]
      · simpa [eq] using inv.continuous j lt
  | advance full =>
    obtain ⟨total,bound⟩ := inv.physical _ full
    refine {inv with
      continuous := ?_, posted := Nat.le_succ_of_le inv.posted,
      total := total, capacity := bound}
    intro i lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier|rfl
    · exact inv.continuous _ earlier
    exact full
  | @post k advance available =>
    refine {inv with
      supply := ?_, posted := available}
    exact fun j => ⟨Nat.le_trans (inv.supply j).1 advance,Nat.le_trans (inv.supply j).2 advance⟩
  | idle => exact {inv with}

theorem invariant (valid : Valid g) (run : Reached g s) : Invariant g s :=
  run.invariant (start g) (by rintro _ _ ⟨_,step⟩ inv; exact preserve valid step inv)

theorem stopped (valid : Valid g) (run : Reached g s) (stop : s.book.cell.stopped = true) :
    ∀ r, (s.atRow g r).reported = g.count ∧ (s.atRow g r).safe = g.count := by
  have inv := invariant valid run
  intro r
  have endReport := (inv.aligned r).report.symm.trans (inv.sound.exitAtEnd stop r)
  obtain ⟨_,_,lo,mid,hi,pub,tot,_⟩ := inv.bounds r
  exact ⟨endReport,by omega⟩

#assert_proof_axioms invariant
#assert_proof_axioms Invariant.bounds
#assert_proof_axioms stopped
end ForwardCredit
