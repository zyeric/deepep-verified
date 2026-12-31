import AHReads

/-! A reverse queue carries actual issues with the same adjacent absolute
endpoints. During a saved true flag F2 has already consumed that row; B
keeps its cursor until the separate visit. Both states retain the sampled
minimum of exactly the same non-skipped rows. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Model)
abbrev Book := History.State 8
abbrev Issue := History.Issue 8
abbrev F := State 8
abbrev A := Action 8
abbrev P := Model 8
abbrev Frame := ForwardCredit.Frame 8

inductive Dues (issues : List Issue) : Nat → List Nat → Nat → Prop
  | nil {k} : Dues issues k [] k
  | cons {k m rest h} (pay : Issue) (known : pay ∈ issues)
      (lo : pay.pre.head = k) (hi : pay.post.head = m) (more : Dues issues m rest h) :
      Dues issues k (m :: rest) h

variable {a : Input} {d c : D} {s : S} {x y : World} {z z' : F} {n i k m : Nat}
  {issues : List Issue} {q : List Nat} {t : P} {r : R} {b : Scanner}

theorem Dues.push (h : Dues issues k q m) (pay : Issue) (lo : pay.pre.head = m) :
    Dues (pay :: issues) k (q ++ [pay.post.head]) pay.post.head := by
  induction h with
  | nil => exact .cons pay List.mem_cons_self lo rfl .nil
  | cons p known l hi _ ih =>
    exact .cons p (List.mem_cons_of_mem _ known) l hi (ih lo)

theorem Dues.pop (h : Dues issues k (i :: q) m) :
    ∃ pay ∈ issues, pay.pre.head = k ∧ pay.post.head = i ∧ Dues issues i q m := by
  cases h with
  | cons p known l hi rest => exact ⟨p,known,l,hi,rest⟩

def cursor (b : Scanner) (s : S) :=
  match b.flags with
  | none => b.cursor
  | some f => if f (activeLane s) then b.cursor+1 else b.cursor

def awaiting (b : Scanner) (s : S) :=
  match b.flags with
  | none => false
  | some f => !f (activeLane s)

structure Aligned (s : S) (b : Scanner) (cell : Credit 8) : Prop where
  issued : cell.head = b.issued s
  cursor : cell.cursor = Lift.cursor b s
  waiting : cell.readingHead = awaiting b s
  sample : cell.sample = b.sample (activeLane s)
  exit : cell.stopped = b.exited

structure Fields (d : D) (s : S) (x : World) (z : F) : Prop where
  lane : ∀ r, z.lane r = (x.endp d r).owner
  bits : ∀ j, z.installed j = true ↔ covered x d s j
  sent : z.ready = (x.wire d s).sent
  published : z.published = (x.wire d s).published
  applied : z.applied = (x.wire d s).applied
  cache : ∀ w, z.observed w = (x.tx s).cache d w
  scanner : Aligned s (x.scan d) z.book.cell
  queue : Dues z.book.issues (x.wire d s).applied (x.wire d s).grants ((x.scan d).issued s)

structure Snapshot (d : D) (x : World) (t : P) : Prop where
  sources : ∀ s, Fields d s x (t.input s)
  outputs : ∀ r, t.output r = (x.endp d r).window

theorem Fields.tick (h : Fields d s x z) (k : Nat) : Fields d s x {z with now := k} :=
  ⟨h.lane,h.bits,h.sent,h.published,h.applied,h.cache,h.scanner,h.queue⟩

theorem Fields.ready (h : Fields d s x z) (ok : x.Sound a) (c : D) :
    ForwardCredit.longest (spec a c d s) z = x.ready d s := by
  have eq (i) : i < ForwardCredit.longest (spec a c d s) z ↔ i < x.ready d s := by
    rw [ForwardCredit.readyIff]
    constructor
    · exact fun hi => ((atSound ok).bitmap d s i).mpr fun j le => (h.bits j).mp (hi.2 j le)
    · exact fun hi => ⟨Nat.lt_of_lt_of_le hi ((ok.tx s).bound d),
        fun j le => (h.bits j).mpr (((atSound ok).bitmap d s i).mp hi j le)⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt fun bad => (Nat.lt_irrefl _) ((eq _).mp bad))
    (Nat.le_of_not_gt fun bad => (Nat.lt_irrefl _) ((eq _).mpr bad))

theorem Fields.reported (h : Fields d s x z)
    (inv : ForwardCredit.Invariant (spec a c d s) z) (r : R) :
    z.book.cell.reported r = (x.ports d r).report s := by
  rw [(inv.aligned r).report]
  unfold ForwardCredit.State.atRow
  rw [h.lane, (ForwardCredit.fields _ _).1]
  rfl

theorem Fields.retired (h : Fields d s x z)
    (inv : ForwardCredit.Invariant (spec a c d s) z) (r : R) :
    z.book.cell.retired r = (x.ports d r).retired := by
  rw [(inv.aligned r).retired]
  unfold ForwardCredit.State.atRow
  rw [h.lane, (ForwardCredit.fields _ _).2.1]
  rfl

theorem Fields.port (h : Fields d s x z) (ok : x.Sound a) (c : D) :
    ForwardCredit.port (spec a c d s) z = column a x c d s := by
  have owner : z.lane = fun r => (x.endp d r).owner := funext h.lane
  have reports (r) : (x.endp d r).owner.reportValue s = (x.ports d r).report s :=
    (atSound ok).observed d s r
  have source : (spec a c d s).key.source = s := rfl
  simp only [ForwardCredit.port,column,ForwardCredit.State.atRow,ForwardCredit.State.issued,
    owner,source,h.ready ok c,h.sent,h.published,h.applied,h.scanner.issued,h.scanner.exit,reports]
  rfl

def cold (a : Input) (c d : D) : P :=
  ⟨ForwardCredit.Joint.startAt (link a c d),fun _ => N9.Batching.empty⟩

theorem coldSnapshot (a : Input) (c d : D) :
    Snapshot d (World.initial a) (cold a c d) := by
  refine ⟨fun s => ⟨fun _ => rfl,?_,rfl,rfl,rfl,fun _ => rfl,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,.nil⟩,fun _ => rfl⟩
  intro j
  change false = true ↔ covered (World.initial a) d s j
  simp [covered,World.initial,DeepEPWindow32.State.covers]

theorem projected (h : Snapshot d x t) (ok : x.Sound a)
    {fs} (path : ForwardCredit.Pipeline.Prefix (link a c d) (a.policy d) t fs) (s : S) :
    ForwardCredit.port (spec a c d s) (t.input s) = column a x c d s ∧
    (column a x c d s).Safe 4 := by
  have eq := (h.sources s).port ok c
  have hcol := (InFlight.Product.project path s).2
  exact ⟨eq,eq ▸ ForwardCredit.projectPort (valid a c d s) hcol.reachable⟩

theorem boundary (h : Snapshot d x t)
    {fs} (path : ForwardCredit.Pipeline.Prefix (link a c d) (a.policy d) t fs)
    (limit : i < a.total d s) (miss : ¬ covered x d s i) (w : W) :
    (InFlight.Product.May (link a c d) (a.policy d) t s w i ↔ i < (x.scan d).issued s + 4) ∧
    (InFlight.Product.May (link a c d) (a.policy d) t s w i ↔
      InFlight.Product.Quick (link a c d) (a.policy d) t s w i) := by
  have absent : (t.input s).installed i = false :=
    Bool.eq_false_iff.mpr fun yes => miss (((h.sources s).bits i).mp yes)
  have iff' := InFlight.Product.boundary (valid a c d) path (src := s) limit absent w
  rw [ForwardCredit.State.issued,(h.sources s).scanner.issued] at iff'
  exact iff'

#assert_proof_axioms coldSnapshot
#assert_proof_axioms projected
#assert_proof_axioms boundary
end Q1.Progress.CreditBridge.Lift
