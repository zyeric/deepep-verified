import BPublic

/-! A rank for actual changes of the native cut. It deliberately says
nothing about the number of unsuccessful attempts between changes. -/
namespace Q1.Progress.Native.Joint.Potential

structure Tracks (x y : Nat) (P : Prop) : Prop where
  le : x ≤ y
  equal : x = y → P

section
variable {x y a b : Nat} {P Q : Prop} {α : Type} {f g : α → Nat} {p : α → Prop}

theorem units (h : x ≤ y) : Tracks x y (x = y) := ⟨h,id⟩

def bit (x : Bool) := if x then 1 else 0

theorem flag {l r : Bool} (h : l = true → r = true) : Tracks (bit l) (bit r) (l = r) := by
  cases l <;> cases r <;> simp_all [bit] <;> constructor <;> simp

theorem Tracks.add (u : Tracks x y P) (v : Tracks a b Q) : Tracks (x+a) (y+b) (P ∧ Q) := by
  have hx := u.le
  have ha := v.le
  exact ⟨by omega,fun eq => ⟨u.equal (by omega),v.equal (by omega)⟩⟩

theorem Tracks.map (u : Tracks x y P) (k : P → Q) : Tracks x y Q :=
  ⟨u.le,fun eq => k (u.equal eq)⟩

theorem list (each : ∀ i, Tracks (f i) (g i) (p i)) (xs : List α) :
    Tracks (xs.map f).sum (xs.map g).sum (∀ i, i ∈ xs → p i) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply ((each x).add ih).map
    intro combined i inside
    rcases List.mem_cons.mp inside with eq | tail
    · subst i; exact combined.1
    · exact combined.2 i tail
end

def total {k : Nat} (f : Fin k → Nat) := ((List.finRange k).map f).sum

theorem all {k : Nat} {f g : Fin k → Nat} {p : Fin k → Prop}
    (each : ∀ i, Tracks (f i) (g i) (p i)) :
    Tracks (total f) (total g) (∀ i, p i) :=
  (list each (List.finRange k)).map fun h i => h i (List.mem_finRange _)

def wire (z : Link) := z.ready + z.sent + z.published + z.issued + z.applied

theorem wires {u v : Link} (e : u.Grows v) : Tracks (wire u) (wire v) (u = v) := by
  apply (((((units e.ready).add (units e.sent)).add (units e.published)).add
    (units e.issued)).add (units e.applied)).map
  rintro ⟨⟨⟨⟨x,y⟩,z⟩,a⟩,b⟩
  cases u; cases v
  simp only [Link.mk.injEq] at *
  exact ⟨x,y,z,a,b⟩

def row (z : Port) :=
  z.report 0 + z.report 1 + z.postedInputs + bit z.retired + z.tail + z.done + z.head

theorem rows {u v : Port} (e : u.Grows v) : Tracks (row u) (row v) (u = v) := by
  have reports := (units (e.report 0)).add (units (e.report 1))
  apply (((((reports.add (units e.posted)).add (flag e.retired)).add (units e.tail)).add
    (units e.done)).add (units e.head)).map
  rintro ⟨⟨⟨⟨⟨⟨l,r⟩,posted⟩,retired⟩,tail⟩,done⟩,head⟩
  have eq : u.report = v.report := by
    funext s
    rcases two s with h|h
    · subst s; exact l
    · subst s; exact r
  cases u; cases v
  simp only [Port.mk.injEq]
  exact ⟨eq,posted,retired,tail,done,head⟩

def domain (x : Cut) (d : D) :=
  bit (x.exited d) + total (fun s => wire (x.link d s)) + total (fun r => row (x.port d r))

def score (x : Cut) := total (fun s => bit (x.joined s)) + total (domain x)

theorem grows {x y : Cut} (e : Grows x y) : Tracks (score x) (score y) (x = y) := by
  have base := all (fun s => flag (e.joined s))
  have fields (d : D) : Tracks (domain x d) (domain y d)
      ((x.exited d = y.exited d ∧ (∀ s, x.link d s = y.link d s)) ∧
        ∀ r, x.port d r = y.port d r) :=
    ((flag (e.exited d)).add (all fun s => wires (e.link d s))).add (all fun r => rows (e.port d r))
  apply (base.add (all fields)).map
  rintro ⟨join,parts⟩
  cases x; cases y
  simp only [Cut.mk.injEq]
  exact ⟨funext join,funext (fun d => funext (parts d).1.2),
    funext (fun d => funext (parts d).2),funext (fun d => (parts d).1.1)⟩

#assert_proof_axioms units
#assert_proof_axioms flag
#assert_proof_axioms Tracks.add
#assert_proof_axioms Tracks.map
#assert_proof_axioms list
#assert_proof_axioms all
#assert_proof_axioms wires
#assert_proof_axioms rows
#assert_proof_axioms grows
end Q1.Progress.Native.Joint.Potential
