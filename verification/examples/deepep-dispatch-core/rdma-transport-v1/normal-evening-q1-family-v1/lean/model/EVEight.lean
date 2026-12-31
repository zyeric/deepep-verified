import EVObstruction

/-! Deletion minimality in one declared family of raw Q1 duties.
The five service classes refine the scheduler premise. They do not
assert a necessary instruction order or minimal hardware semantics. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Eight
set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

inductive Service where
  | localStep | deliver | apply | forward | receive
  deriving DecidableEq

def role : Site → Service
  | .deliver .. => .deliver
  | .apply .. => .apply
  | .waitCopy .. => .forward
  | .finishRead .. => .receive
  | _ => .localStep

inductive Duty where
  | serve (s : Service)
  | visible | origin | vote
  deriving DecidableEq

variable {B : Launch} {v : Pair.Trace B}

def Holds (v : Pair.Trace B) : Duty → Prop
  | .serve s => ∀ c j, role j = s → (v.channel c).Offered j
  | .visible => SettledSamples v
  | .origin => ∀ i c w l x j, ¬ Jumped v i c w l x j
  | .vote => ∀ i c d, ¬ LastVote v i c d

theorem tests : ReadsLegal v ↔ Holds v .origin ∧ Holds v .vote := by
  constructor
  · exact fun h => ⟨fun i c w l x j g => h i (.inl ⟨c,w,l,x,j,g⟩),
      fun i c d g => h i (.inr ⟨c,d,g⟩)⟩
  rintro ⟨orig,votes⟩ i (⟨c,w,l,x,j,g⟩ | ⟨c,d,g⟩)
  · exact orig i c w l x j g
  exact votes i c d g

theorem served (r : RetryService v) (s : Service) : Holds v (.serve s) :=
  fun c j _ => r.each c j.kind j rfl

theorem schedule (cold : v.state 0 = Pair.initial B) (h : ∀ s, Holds v (.serve s)) :
    Transit.Scheduled v := by
  have fair (c : D) (a : Kind) : (v.channel c).FairKind a :=
    fun j _ => h (role j) c j rfl
  exact ⟨fun c => fair c _,fun c => Transit.transport cold c (fair c _),
    fun c => Transit.copies c (fair c _)⟩

theorem parameters (cold : v.state 0 = Pair.initial B) :
    (∀ j, Holds v j) ↔ RetryService v ∧ SettledSamples v ∧ ReadsLegal v := by
  constructor
  · intro h
    exact ⟨Transit.retry (schedule cold (fun s => h (.serve s))),h .visible,
      tests.mpr ⟨h .origin,h .vote⟩⟩
  rintro ⟨r,stable,legal⟩ j
  cases j with
  | serve s => exact served r s
  | visible => exact stable
  | origin => exact (tests.mp legal).1
  | vote => exact (tests.mp legal).2

theorem outcome (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) : (∀ j, Holds v j) ↔ ∃ m, Timeline u fit v m :=
  (parameters cold).trans (single u fit cold).exact

section Fixed
open Independent (fits stale split hole)
local notation "base0" => Independent.B
local notation "input0" => Independent.payload

def Lost (j : Duty) :=
  ∃ v : Pair.Trace base0, v.state 0 = Pair.initial base0 ∧
    (∀ i, i ≠ j → Holds v i) ∧ ¬ Holds v j ∧ ¬ ∃ m, Timeline input0 fits v m

theorem exampleOf {j : Duty} {w : Pair.Trace base0} (init : w.state 0 = Pair.initial base0)
    (other : ∀ i, i ≠ j → Holds w i) (bad : ¬ Holds w j) : Lost j :=
  ⟨w,init,other,bad,fun win => bad ((outcome input0 fits init).mpr win j)⟩

theorem absent {k : Site} (gap : Omit.Gap k) : Lost (.serve (role k)) := by
  obtain ⟨f,lost,_⟩ := gap
  have init : (play base0 f).state 0 = Pair.initial base0 := rfl
  have legal := (accepted_iff init).mp lost.accepted
  refine exampleOf init ?_ (fun held => (lost.exact 1 k).mp (held 1 k rfl) rfl)
  intro i ne
  cases i with
  | serve s =>
    intro c j eq
    apply (lost.exact c j).mpr
    intro hit
    have same : j = k := congrArg Prod.snd hit
    exact ne (congrArg Duty.serve (eq.symm.trans (congrArg role same)))
  | visible => exact lost.stable
  | origin => exact (tests.mp legal).1
  | vote => exact (tests.mp legal).2

theorem omission (j : Duty) : Lost j := by
  cases j with
  | serve s =>
    obtain ⟨a,b,c,d,e⟩ := Omit.five
    cases s with
    | localStep => exact absent e
    | deliver => exact absent a
    | apply => exact absent b
    | forward => exact absent c
    | receive => exact absent d
  | visible =>
    obtain ⟨init,r,bad,o,a,_⟩ := Independent.table.visibilityOnly
    refine exampleOf init ?_ bad
    intro i ne
    cases i with
    | serve s => exact served r s
    | visible => exact (ne rfl).elim
    | origin => exact o
    | vote => exact a
  | origin =>
    obtain ⟨init,r,stable,bad,a,_⟩ := Independent.table.originOnly
    refine exampleOf init ?_ bad
    intro i ne
    cases i with
    | serve s => exact served r s
    | visible => exact stable
    | origin => exact (ne rfl).elim
    | vote => exact a
  | vote =>
    obtain ⟨init,r,stable,o,bad,_⟩ := Independent.table.voteOnly
    refine exampleOf init ?_ bad
    intro i ne
    cases i with
    | serve s => exact served r s
    | visible => exact stable
    | origin => exact o
    | vote => exact (ne rfl).elim

theorem minimal (keep : Duty → Prop) :
    (∀ v : Pair.Trace base0, v.state 0 = Pair.initial base0 →
      (∀ j, keep j → Holds v j) → ∃ m, Timeline input0 fits v m) ↔ ∀ j, keep j := by
  constructor
  · intro suff j
    apply Classical.byContradiction
    intro drop
    obtain ⟨v0,cold,other,_,off⟩ := omission j
    exact off (suff v0 cold fun i on => other i (fun eq => drop (eq ▸ on)))
  exact fun all _ init h => (outcome input0 fits init).mp (fun j => h j (all j))

end Fixed

#assert_proof_axioms tests
#assert_proof_axioms served
#assert_proof_axioms schedule
#assert_proof_axioms parameters
#assert_proof_axioms outcome
#assert_proof_axioms exampleOf
#assert_proof_axioms absent
#assert_proof_axioms omission
#assert_proof_axioms minimal
#print axioms minimal
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Eight
