import ChainWalk
import CommVerify.Readers.History
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

open CommVerify.Readers.History
-- Logical cuts, in a common order across the two source queues and eight
-- forwarders. A notice may cover a whole prefix. A report can cover misses.
structure Send where
  head : Nat
  admit : Nat
  posted : Nat
  deriving Inhabited
structure Stamp where
  upper : Nat
  inspect : Nat
  report : Nat
  deriving Inhabited
structure Line where
  walk : Walk
  marks : D → List Stamp

structure Channel where
  p : Streams
  capacity : Nat
  chunk : Nat
  send : D → List Send
  line : Reader → Line

namespace Channel
variable (a : Channel)
def n (s : D) := (a.p s).length
abbrev T (s : D) := Fin (a.n s)
abbrev path (r : Reader) := (a.line r).walk
abbrev queue (r : Reader) := (a.path r).q
def tx (s : D) (i : Nat) := ((a.send s)[i]?).getD default
def rx (r : Reader) (s : D) (i : Nat) := (((a.line r).marks s)[i]?).getD default
def slot (s : D) (j : a.T s) := j.val % a.capacity
def cfg (s : D) : Config 8 := ⟨a.n s,a.chunk,fun r i => (a.rx r s i).report⟩
def batchMark (r : Reader) (b : Batch) :=
  ∀ i ∈ List.range' b.lo (b.hi-b.lo),
    (a.rx r b.s i).upper=b.upper ∧
    (a.rx r b.s i).report=(a.rx r b.s b.lo).report

instance (r : Reader) (b : Batch) : Decidable (a.batchMark r b) := by unfold batchMark;infer_instance

def bound (s : D) (r : Reader) (i : a.T s) :=
  let t := a.rx r s i
  i.val < t.upper ∧ t.upper ≤ a.n s ∧
  (a.tx s (t.upper-1)).posted < t.inspect ∧ t.inspect < t.report
instance (s : D) (r : Reader) (i : a.T s) : Decidable (a.bound s r i) := by
  unfold bound;dsimp only;infer_instance

def forward (s : D) :=
  (a.send s).length=a.n s ∧
  (∀ i : a.T s, (a.tx s i).admit < (a.tx s i).posted ∧
    (i.val+1<a.n s → (a.tx s i).posted ≤ (a.tx s (i.val+1)).posted)) ∧
  ∀ r, ((a.line r).marks s).length=a.n s ∧ ∀ i : a.T s, a.bound s r i
instance (s : D) : Decidable (a.forward s) := by unfold forward;infer_instance

-- A Grant is the measured new head and a logical issue cut. Actual
-- reader flags and head values are separate actions in the replay.
abbrev Grant := Nat × Nat
abbrev Tape := List (Action 8)
def copied (s : D) (grants : List Grant) :=
  ∀ j : a.T s, let t := a.tx s j
    j.val < t.head+a.capacity ∧ t.head ≤ j.val ∧
      (t.head=0 ∨ ∃ g ∈ grants, g.1=t.head ∧ g.2<t.admit)
instance (s : D) (gs : List Grant) : Decidable (a.copied s gs) := by
  unfold copied;dsimp only;infer_instance

def entries (z : State 8) := z.issues.reverse.map fun i => (i.post.head,i.sent)
def replay (s : D) (ops : Tape) (gs : List Grant) : Bool :=
  match CommVerify.replay (tick (a.cfg s)) ops {} with
  | none => false
  | some z => z.cell.stopped && entries z == gs && decide (a.copied s gs)

def reports (ops : Tape) (r : Reader) :=
  ops.filterMap fun x => match x with
    | .report i t => if i=r then some t else none
    | _ => none

def accepted (s : D) (ops : Tape) (gs : List Grant) :=
  a.replay s ops gs = true ∧
  ∀ r : Reader, reports ops r =
    ((a.path r).log.filter (fun b => b.s == s)).map Batch.hi
instance (s : D) (ops : Tape) (gs : List Grant) : Decidable (a.accepted s ops gs) := by
  unfold accepted;infer_instance

theorem actual (s : D) (ops : Tape) (gs : List Grant) (pos : 0 < a.chunk)
    (ok : a.accepted s ops gs) :
    a.copied s gs ∧ ∀ g ∈ gs, ∀ r, ∀ i : a.T s, i.val < g.1 → (a.rx r s i).report < g.2 := by
  have hg := ok.1
  unfold replay at hg
  cases eq : CommVerify.replay (tick (a.cfg s)) ops {} with
  | none => simp [eq] at hg
  | some z =>
    simp only [eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hg
    refine ⟨hg.2,?_⟩
    intro g mem r i lt
    rw [← hg.1.2] at mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    have positive : 0 < (a.cfg s).chunk := pos
    exact CommVerify.Readers.History.covered
      ((CommVerify.Readers.History.valid positive eq).saved b (List.mem_reverse.mp hb)) positive r lt

structure History (s : D) : Prop where
  verified : ∃ ops gs, a.accepted s ops gs

structure Valid : Prop where
  cap : 0 < a.capacity
  positive : 0 < a.chunk
  route : ∀ r, (a.path r).Valid a.p r
  marks : ∀ r, ∀ b ∈ (a.path r).log, a.batchMark r b
  txOrder : ∀ s, a.forward s
  control : ∀ s, a.History s

namespace Valid
variable {a} (h : a.Valid)
include h

theorem guarded (s : D) :
    ∃ gs, a.copied s gs ∧ ∀ g ∈ gs, ∀ r, ∀ i : a.T s, i.val < g.1 →
      (a.rx r s i).report < g.2 := by
  obtain ⟨ops,gs,hg⟩ := (h.control s).verified
  exact ⟨gs,a.actual s ops gs h.positive hg⟩

theorem earlier (s : D) (r : Reader) (i j : a.T s) (lt : i.val<j.val)
    (same : a.slot s i = a.slot s j) : (a.rx r s i).report < (a.tx s j).admit := by
  obtain ⟨gs,all,valid⟩ := h.guarded s
  have gap := Q.distance h.cap lt same
  obtain ⟨inside,_,hd⟩ := all j
  rcases hd with zero|⟨g,mem,head,prev⟩
  · omega
  exact Nat.lt_trans (valid g mem r i (by omega)) prev

theorem monotone (s : D) (i j : Nat) (lo : i ≤ j) (hi : j < a.n s) :
    (a.tx s i).posted ≤ (a.tx s j).posted := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega))
      (((h.txOrder s).2.1 ⟨j,by omega⟩).2 hi)

theorem window (s : D) (r : Reader) (i : a.T s) :
    (a.tx s i).admit < (a.tx s i).posted ∧
    (a.tx s i).posted < (a.rx r s i).inspect ∧ (a.rx r s i).inspect < (a.rx r s i).report := by
  obtain ⟨lo,hi,f,l⟩ := ((h.txOrder s).2.2 r).2 i
  exact ⟨((h.txOrder s).2.1 i).1, Nat.lt_of_le_of_lt (h.monotone s i _ (by omega) (by omega)) f,l⟩

end Valid
#assert_proof_axioms Valid.guarded
#assert_proof_axioms Valid.earlier
end Channel
end CommVerify.DeepEP.Normal.Chain
