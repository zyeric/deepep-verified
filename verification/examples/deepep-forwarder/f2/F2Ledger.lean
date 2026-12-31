import F2Batch
import CommVerify.Readers.History

namespace ForwardCredit
open CommVerify CommVerify.Readers
open N9.ForwarderBatch (Inputs Source Event)

structure Key where
  call : Nat
  allocation : Nat
  domain : Fin 2
  channel : Fin 2
  source : Source
  device : Fin 8 := 0
  deriving DecidableEq, Repr

structure Spec (n : Nat) where
  key : Key
  count : Nat
  cap : Nat
  chunk : Nat
  lane : Fin n → Inputs

variable {n : Nat}

structure Valid (g : Spec n) : Prop where
  readers : 0 < n
  capacity : 0 < g.cap
  positive : 0 < g.chunk
  well : ∀ r, (g.lane r).wellFormed
  lengths : ∀ r, (g.lane r).total g.key.source = g.count
  ring : ∀ r, (g.lane r).rdmaCapacity = g.cap

def Spec.config (g : Spec n) (finish : Fin n → Nat → Nat) : History.Config n :=
  ⟨g.count, g.chunk, finish⟩

/-- The stronger frontier is the actual report, even on a retired row.
This is available because the normal loop exits after the last store
(or with the zero initializer on an empty column). -/
def Sound (g : Spec n) (h : History.State n) :=
  h.cell.Sound g.count h.cell.reported

structure Match (h : History.State n) (r : Fin n) (v : View) : Prop where
  report : h.cell.reported r = v.reported
  done : h.done r = v.safe
  retired : h.cell.retired r = v.retired

/-- Clock times are global frame indices, including non-credit actions. -/
inductive Delta where
  | quiet | finish (ticket : Nat) | store (value : Nat) | exit
  deriving DecidableEq, Repr

def delta (a b : View) : Delta :=
  if a.safe < b.safe then .finish a.safe
  else if a.reported < b.reported then .store b.reported
  else if a.retired != b.retired then .exit
  else .quiet

def Delta.action (r : Fin n) : Delta → Option (History.Action n)
  | .quiet => none
  | .finish i => some (.complete r i)
  | .store k => some (.report r k)
  | .exit => some (.retire r)

/-- No report, retirement, completion or prefix bound is required as
a guard on a source transition. The relation to History.tick is proved
below. Each action changes exactly one component of this column. -/
def update (h : History.State n) (r : Fin n) (now : Nat) : Delta → History.State n
  | .quiet => h
  | .finish i => {h with done := Completion.bind h.done r (i+1), clock := max h.clock (now+1)}
  | .store k => {h with
      cell := {h.cell with reported := Completion.bind h.cell.reported r k}
      seen := Completion.bind h.seen r (k :: h.seen r)}
  | .exit => {h with cell := {h.cell with retired := Completion.bind h.cell.retired r true}}

theorem other {h : History.State n} {r j : Fin n} {v : View} {now : Nat} {d : Delta}
    (mapped : Match h j v) (ne : j ≠ r) : Match (update h r now d) j v := by
  cases d <;> constructor <;> simp [update,ne,mapped.report,mapped.done,mapped.retired]

def HStep (g : Spec n) (f : Fin n → Nat → Nat) (h : History.State n)
    (a : Option (History.Action n)) (t : History.State n) : Prop :=
  match a with
  | none => h = t
  | some op => History.tick (g.config f) op h = some t

def Timed (f : Fin n → Nat → Nat) (now : Nat) : Option (History.Action n) → Prop
  | some (.complete r i) => f r i = now
  | _ => True

theorem readerUpdate {g : Spec n} {h : History.State n} {r : Fin n} {v w : View} {e : Event}
    (valid : Valid g) (change : Change (g.lane r) g.key.source v e w)
    (aligned : Match h r v) (inv : Sound g h) (lower : v.reported ≤ v.safe)
    (upper : w.safe ≤ g.count) (now : Nat) :
    let d := delta v w
    let t := update h r now d
    Match t r w ∧ Sound g t ∧
    ∀ f, Timed f now (d.action r) → HStep g f h (d.action r) t := by
  have hr := aligned.report
  have hd := aligned.done
  have hb := aligned.retired
  cases change with
  | same | inspect | copy =>
    simp only [delta,Nat.lt_irrefl,↓reduceIte,bne_self_eq_false,Bool.false_eq_true,
      Delta.action,update,HStep]
    exact ⟨⟨hr,hd,hb⟩,inv,fun _ _ => trivial⟩
  | skip | wait =>
    simp only [delta,Nat.lt_succ_self,↓reduceIte,Delta.action,update,HStep,Timed]
    refine ⟨⟨hr,by simp,hb⟩,inv,?_⟩
    intro f whenDone
    simp only at upper
    simp [History.tick,Spec.config,hd,whenDone,show _ < g.count from upper]
  | report _ active grew =>
    simp only [delta,Nat.lt_irrefl,grew,↓reduceIte,Delta.action,update,HStep]
    have issued : h.cell.report r v.safe = some
        {h.cell with reported := Completion.bind h.cell.reported r v.safe} := by
      simp [Credit.report,hb,hr,active,grew]
    have grows : ∀ j, h.cell.reported j ≤ Completion.bind h.cell.reported r v.safe j := by
      intro j
      by_cases eq : j = r
      · subst j; simpa [hr] using lower
      · simp [eq]
    have bounded : ∀ j, Completion.bind h.cell.reported r v.safe j ≤ g.count := by
      intro j
      by_cases eq : j = r
      · subst j; simpa using upper
      · simpa [eq] using inv.doneBound j
    have next := (inv.advance grows bounded).report (by simp) issued
    exact ⟨⟨by simp,hd,hb⟩,next,fun f _ => by simp [History.tick, hd, issued]⟩
  | retire _ active last =>
    simp only [delta,Nat.lt_irrefl,active,↓reduceIte,show (false != true) = true by decide,Delta.action,update,HStep]
    have finalReport : h.cell.reported r = g.count := hr.trans (last.trans (valid.lengths r))
    have finalDone : h.done r = g.count := by
      simp only at upper
      omega
    have retired : h.cell.retire r true = some
        {h.cell with retired := Completion.bind h.cell.retired r true} := by
      simp [Credit.retire,hb,active]
    exact ⟨⟨hr,hd,by simp⟩,inv.retire (fun _ => finalReport) retired,
      fun f _ => by simp [History.tick,Spec.config,finalDone,retired]⟩

variable {g : Spec n} {h t : History.State n}

/-- The coordinator may repeatedly read stale reports or false flags.
A true flag and a head sample are distinct actions. A scan with no
active rows halts this column without forcing a final payment. -/
inductive Poll (n : Nat) where
  | flag (r : Fin n) (value : Bool)
  | head (r : Fin n) (value : Nat)
  | close

def Poll.action (now : Nat) : Poll n → History.Action n
  | .flag r v => .flag r v
  | .head r k => .load r k
  | .close => .commit now

def Scan (g : Spec n) (h : History.State n) (now : Nat) (p : Poll n) (t : History.State n) :=
  History.tick (g.config (fun _ _ => 0)) (p.action now) h = some t

theorem scan_step {now : Nat} {p : Poll n} (step : Scan g h now p t) (f : Fin n → Nat → Nat) :
    HStep g f h (some (p.action now)) t := by
  cases p <;> exact step

theorem scan_update {now : Nat} {p : Poll n} (valid : Valid g)
    (step : Scan g h now p t) (inv : Sound g h) :
    Sound g t ∧ h.cell.head ≤ t.cell.head ∧
    t.cell.reported = h.cell.reported ∧ t.cell.retired = h.cell.retired ∧ t.done = h.done ∧
    (∀ i ∈ t.issues, i.post.head ≤ t.cell.head ∨ i ∈ h.issues) := by
  have advance {obs : Observation} {c : Credit n}
      (ok : h.cell.coordinate .minimum g.chunk obs = some c) :
      c.reported = h.cell.reported ∧ c.retired = h.cell.retired := by
    cases obs <;> simp only [Credit.coordinate] at ok
    all_goals repeat first | split at ok | contradiction
    all_goals cases ok <;> exact ⟨rfl,rfl⟩
  cases p <;> simp only [Scan,Poll.action,History.tick] at step
  all_goals
    split at step
    · obtain ⟨c,edge,rfl⟩ := Option.map_eq_some_iff.mp step
      obtain ⟨hr,hb⟩ := advance edge
      obtain ⟨sound,mono⟩ := inv.coordinate valid.positive edge
      refine ⟨?_,mono,hr,hb,rfl,?_⟩
      · unfold Sound
        simp only [hr]
        exact sound
      · intro i mem
        simp only at mem
        first
        | exact .inr mem
        | split at mem
          · rcases List.mem_cons.mp mem with rfl|old
            · exact .inl (Nat.le_refl _)
            · exact .inr old
          · exact .inr mem
    · contradiction

#assert_proof_axioms readerUpdate
#assert_proof_axioms scan_update
end ForwardCredit
