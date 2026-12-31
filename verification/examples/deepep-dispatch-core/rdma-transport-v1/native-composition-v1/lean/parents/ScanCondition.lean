import ScanReturns

/-! A smaller scanner contract. Distinguish only a row, the kind of
load and one local yes/no fact. There is no requirement on a whole
scan, all counters in a row, consecutive instructions or a time bound. -/
namespace Q1.Progress.Extra.Checkpoint
open N9.CoordinatorWindow.Projected (activeLane lane_source_active)
open CommVerify.Readers (Credit)

def StartRow (k : Nat) (b : Scanner) :=
  b.exited = false ∧ b.cursor = k ∧ b.flags = none

def Vote (r : R) (b : Scanner) := StartRow r.val b ∧ b.empty = true

def High (s : S) (b : Scanner) :=
  ∃ m, b.sample (activeLane s) = some m ∧ b.issued s + 2 ≤ m

def Possible (s : S) (b : Scanner) := b.sample (activeLane s) = none ∨ High s b

def Report (r : R) (s : S) (b : Scanner) :=
  b.exited = false ∧ b.cursor = r.val ∧ Possible s b ∧
    ∃ f, b.flags = some f ∧ f (activeLane s) = false

variable {a : Input} (u : Run a) (d : D)

def atBoard (p : Scanner → Prop) (i : Nat) := p ((u.state i).scan d)

def rowResult (r : R) (i : Nat) :=
  ∀ l, u.values i (.retired d r) l = ((u.cut i).port d r).retired.toNat

def observed (r : R) (s : S) (i : Nat) :=
  min (((u.cut i).link d s).issued+2) (((u.cut i).port d r).report s) ≤
    u.values i (.report d r s) (activeLane s)

def FlagReads :=
  ∀ r, Response u (.scan d) (atBoard u d (Vote r)) (rowResult u d r)
def ColumnReads (s : S) :=
  ∀ r, Response u (.scan d) (atBoard u d (Report r s)) (observed u d r s)

theorem actualFlag {i r} (h : SameTry u (.scan d) (atBoard u d (Vote r)) i) (l) :
    (u.state i).asks a l (u.site i) = some (.retired d r) := by
  obtain ⟨site,⟨live,atRow,clear⟩,_⟩ := h
  simp [World.asks,site,live,atRow,clear]

theorem actualColumn {i r s} (h : SameTry u (.scan d) (atBoard u d (Report r s)) i) :
    (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) := by
  obtain ⟨site,live,atRow,_,f,flags,g⟩ := h
  simp [World.asks,site,live,atRow,flags,g]

theorem fromLatest (fresh : u.Visible) : FlagReads u d ∧ ∀ s, ColumnReads u d s := by
  have sooner := fresh.fresh
  constructor
  · intro r h
    exact (h.eventually sooner).weaken fun i e => ⟨e.1,fun l => congrFun (congrFun e.2 _ ) l⟩
  · intro s r h
    apply (h.eventually sooner).weaken
    intro i e
    refine ⟨e.1,?_⟩
    unfold observed
    rw [e.2]; exact Nat.min_le_right _ _

variable {d} {r : R} {b : Scanner} {p : Ports} {v : ScanRead} {s : S}

theorem starts (h : StartRow r.val b) : b.tick p v = b.observe p v r := by
  simp [Scanner.tick,h.1,h.2.1,h.2.2]

theorem visits {f} (live : b.exited = false) (atRow : b.cursor = r.val) (saved : b.flags = some f) :
    b.tick p v = b.visit p v r f := by
  simp [Scanner.tick,live,atRow,saved]

def Skips (r : R) (b : Scanner) :=
  b.exited = false ∧ b.cursor = r.val ∧ b.flags = some (fun _ => true) ∧ b.empty = true

theorem acceptFlag (pre : Vote r b) (retired : (p r).retired = true)
    (read : ∀ l, v.flag l r = true) : Skips r (b.tick p v) := by
  rw [starts pre.1]
  exact ⟨pre.1.1,pre.1.2.1,by simp [Scanner.observe,retired,read],pre.2⟩

theorem ignoreFlag (pre : Skips r b) :
    StartRow (r.val+1) (b.tick p v) ∧ (b.tick p v).empty = true := by
  rw [visits pre.1 pre.2.1 pre.2.2.1]
  exact ⟨⟨pre.1,congrArg Nat.succ pre.2.1,rfl⟩,by simpa [Scanner.visit,Scanner.empty] using pre.2.2.2⟩

theorem mustRead (pre : StartRow r.val b) (ok : Possible s b) (live : (p r).retired = false) :
    Report r s (b.tick p v) := by
  rw [starts pre]
  exact ⟨pre.1,pre.2.1,ok,_,rfl,by simp [live]⟩

theorem record (pre : Report r s b) (old : b.issued s + 2 ≤ (p r).report s)
    (sample : b.issued s + 2 ≤ v.head (activeLane s) r) :
    StartRow (r.val+1) (b.tick p v) ∧ High s (b.tick p v) := by
  obtain ⟨live,atRow,ok,f,held,active⟩ := pre
  rw [visits live atRow held]
  refine ⟨⟨live,congrArg Nat.succ atRow,rfl⟩,?_⟩
  have low := Nat.le_min.mpr ⟨sample,old⟩
  rcases ok with none | ⟨m,prev,hi⟩
  · exact ⟨_,by simp [Scanner.visit,active,none,Credit.merge],low⟩
  · exact ⟨_,by simp [Scanner.visit,active,prev,Credit.merge],Nat.le_min.mpr ⟨hi,low⟩⟩

theorem pay (pre : StartRow 8 b) (high : High s b) :
    b.issued s < (b.tick p v).issued s := by
  obtain ⟨m,value,large⟩ := high
  have nonempty : b.empty ≠ true := fun e => by
    have no := (Scanner.empty_iff b).mp e (activeLane s)
    rw [value] at no
    contradiction
  have enough : 2 ≤ m - b.issued s := by omega
  simp [Scanner.tick,pre.1,pre.2.1,Scanner.finish,nonempty,Scanner.paid,value,Credit.commitHead,enough]
  omega

theorem leave (pre : StartRow 8 b) (yes : b.empty = true) : (b.tick p v).exited = true := by
  simp [Scanner.tick,pre.1,pre.2.1,Scanner.finish,yes]

#assert_proof_axioms actualFlag
#assert_proof_axioms actualColumn
#assert_proof_axioms fromLatest
#assert_proof_axioms pay
#assert_proof_axioms record
end Q1.Progress.Extra.Checkpoint
