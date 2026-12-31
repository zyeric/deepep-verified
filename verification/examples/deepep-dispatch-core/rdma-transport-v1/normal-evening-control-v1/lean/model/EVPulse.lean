import EAMonitorFullLookup
import W2Mask

/-! The control alphabet consists of actual effective loads and strict
changes of one Q1 word. A write bears its POST-state index (zero for
initialization). A load bears the index of the offer and the issuing lane.
Repeated stores of the same number are not distinct writes of this
versioned-word model. They remain distinct attempts in the native log. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
open CommVerify.EventGraph (Program Execution Consistent)
open Q1.Progress.Evening (AtRead Birth Origin Backed)
open Q1.Progress.Evening.Monitor.AllWords (record query_iff)
open scoped Classical
set_option maxRecDepth 12288
set_option maxHeartbeats 3600000
variable {B : Launch} {v : Pair.Trace B} {n k i j : Nat} {c : D} {w : Word} {l : L}

inductive Node where
  | put (c : D) (w : Word) (j : Nat)
  | get (c : D) (w : Word) (i : Nat) (l : L)
  deriving DecidableEq

def key : Node → D × Word
  | .put c w _ | .get c w .. => (c,w)

def clock : Node → Nat
  | .put _ _ j => j
  | .get _ _ i _ => i+1

/-- There is exactly one write site per (channel,word,post-cut).
The ordering is by cut, not by comparing sampled numbers. -/
def Writes (v : Pair.Trace B) (n : Nat) : Node → Prop
  | .put c w j => j ≤ n ∧ ∀ t, t < j →
      w.value ((v.channel c).cut t) < w.value ((v.channel c).cut j)
  | .get .. => False

def Reads (v : Pair.Trace B) (n : Nat) : Node → Prop
  | .put .. => False
  | .get c w i l => i < n ∧ AtRead (v.channel c) i w l

def live (v : Pair.Trace B) (n k : Nat) (a : Node) :=
  clock a ≤ k ∧ (Writes v n a ∨ Reads v n a)

def number (v : Pair.Trace B) : Node → Nat
  | .put c w j => w.value ((v.channel c).cut j)
  | .get c w i l => (v.channel c).values i w l

/-- A missing ledger entry leaves an intentionally ill-typed self
reference. It cannot pass Consistent and never inserts a ghost source. -/
def source (v : Pair.Trace B) : Node → Node
  | .put c w j => .put c w j
  | .get c w i l =>
    match (record (v.channel c) i w).lookup ((v.channel c).values i w l) with
    | some j => .put c w j
    | none => .get c w i l

noncomputable def code (v : Pair.Trace B) (n : Nat) : Program Node (D × Word) Nat where
  access a := if Reads v n a then .read else if Writes v n a then .write else .other
  address := key
  writeValue := number v
  programOrder _ _ := False
  release := Writes v n
  acquire := Reads v n
  scopeCompatible a b := key a = key b
  initializes a := clock a = 0

def run (v : Pair.Trace B) (n : Nat) : Execution Node Nat where
  readsFrom := source v
  readValue := number v
  coherence a b := Writes v n a ∧ Writes v n b ∧ key a = key b ∧ clock a < clock b
  cause a b := Reads v n b ∧ source v b = a

variable {a b r : Node}

theorem disjoint : Writes v n a → ¬ Reads v n a := by
  cases a <;> simp [Writes,Reads]

theorem rd : (code v n).access a = .read ↔ Reads v n a := by
  by_cases h : Reads v n a
  · simp [code,h]
  simp [code,h]
  split <;> simp

theorem wr : (code v n).access a = .write ↔ Writes v n a := by
  by_cases h : Writes v n a
  · simp [code,h,disjoint h]
  simp [code,h]
  split <;> simp

theorem writerKey (x : Writes v n a) (y : Writes v n b)
    (loc : key a = key b) (atTime : clock a = clock b) : a = b := by
  cases a with
  | get => exact False.elim x
  | put c w j =>
    cases b with
    | get => exact False.elim y
    | put d u t =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj loc
      exact congrArg (Node.put c w) atTime

theorem signal_iff : Writes v n (.put c w (j+1)) ↔
    j < n ∧ w.value ((v.channel c).cut j) < w.value ((v.channel c).cut (j+1)) := by
  refine ⟨fun g => ⟨g.1,g.2 j (Nat.lt_succ_self _)⟩,fun g => ⟨g.1,?_⟩⟩
  intro t lt
  exact Nat.lt_of_le_of_lt (Evening.monotone (v.channel c) w (Nat.le_of_lt_succ lt)) g.2

theorem source_iff : source v (.get c w i l) = .put c w j ↔
    Birth (v.channel c) i w l j := by
  rw [← query_iff]
  cases h : (record (v.channel c) i w).lookup ((v.channel c).values i w l) <;> simp [source,h]

theorem backed (ok : Backed v n) (h : Reads v n r) :
    Writes v n (source v r) ∧ key (source v r) = key r ∧
      number v r = number v (source v r) ∧ clock (source v r) < clock r := by
  cases r with
  | put => exact False.elim h
  | get c w i l =>
    obtain ⟨j,birth⟩ := (ok c i h.1 w l h.2).birth
    rw [source_iff.mpr birth]
    exact ⟨⟨Nat.le_trans birth.earlier (Nat.le_of_lt h.1),
      fun t lt => Nat.lt_of_lt_of_eq (birth.first t lt) birth.value.symm⟩,rfl,birth.value.symm,
      Nat.lt_succ_of_le birth.earlier⟩

theorem valid (ok : Backed v n) : Consistent (code v n) (run v n) := by
  constructor
  · exact fun rd0 => wr.mpr (backed ok (rd.mp rd0)).1
  · exact fun rd0 => (backed ok (rd.mp rd0)).2.1
  · exact fun rd0 => (backed ok (rd.mp rd0)).2.2.1
  · exact fun edge => False.elim edge
  · exact fun rd0 _ _ _ => ⟨rd.mp rd0,rfl⟩
  · intro a b c left right
    exact False.elim (disjoint (backed ok right.1).1 (right.2.symm ▸ left.1))
  · intro a p
    exact disjoint (backed ok p.1).1 (p.2.symm ▸ p.1)
  · exact fun p => ⟨wr.mpr p.1,wr.mpr p.2.1,p.2.2.1⟩
  · exact fun p q => ⟨p.1,q.2.1,p.2.2.1.trans q.2.2.1,Nat.lt_trans p.2.2.2 q.2.2.2⟩
  · exact fun a p => Nat.lt_irrefl _ p.2.2.2
  · intro a b left right loc apart
    have x := wr.mp left
    have y := wr.mp right
    rcases Nat.lt_trichotomy (clock a) (clock b) with lt|eq|gt
    · exact .inl ⟨x,y,loc,lt⟩
    · exact False.elim (apart (writerKey x y loc eq))
    exact .inr ⟨y,x,loc.symm,gt⟩
  · intro a b _ right _ edge
    exact False.elim (disjoint (wr.mp right) edge.1)
  · intro a b x y e h g
    exact ⟨wr.mp x,wr.mp y,e,by rw [show clock a = 0 from h]; exact Nat.pos_of_ne_zero g⟩
  intro a b edge comm
  cases comm with
  | readsFrom get => exact disjoint (backed ok edge.1).1 (edge.2.symm ▸ rd.mp get)
  | fromRead get co =>
    have same : (run v n).readsFrom b = a := edge.2
    rw [same] at co
    exact Nat.lt_irrefl _ co.2.2.2

theorem valid_iff : Consistent (code v n) (run v n) ↔ Backed v n := by
  refine ⟨?_,valid⟩
  intro ok c i lt w l asked
  have put : Writes v n (source v (.get c w i l)) :=
    wr.mp (ok.rfIsWrite (r := .get c w i l) (rd.mpr ⟨lt,asked⟩))
  cases seen : (record (v.channel c) i w).lookup ((v.channel c).values i w l) with
  | some j =>
    have b := (query_iff _ _ _ _ _).mp seen
    exact ⟨j,b.earlier,b.value⟩
  | none =>
    simp only [source,seen,Writes] at put

#assert_proof_axioms disjoint
#assert_proof_axioms rd
#assert_proof_axioms wr
#assert_proof_axioms writerKey
#assert_proof_axioms signal_iff
#assert_proof_axioms source_iff
#assert_proof_axioms backed
#assert_proof_axioms valid
#assert_proof_axioms valid_iff
#print axioms valid_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
