import AMGenerations
import AMAligned

/-! Compare named pairs of accesses. A Direct.Stage is fixed, while the
reader row may vary, including between repeated generations of a cell.
The output reading in the supplied map is the host sample on the
constructed graph. The independent device fetch remains a separate event. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F Use XWord)
open Direct (Row Stage cell ticket)
open EveningC (Read)
open EveningC.SerialCut (program prior)
open _root_.W2.Stream (Posting Event Issue Ended issuedRow endedRow pack load
  fill pull deposit take store stage emit fetch)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}

structure Visit (v : Pair.Trace B) (d : D) (n : Nat) where
  row : Row v d n
  clock : Clocks
  line : EveningC.At row clock

variable (a : Visit v d n)

def Visit.issue := issuedRow a.row
def Visit.endAt := endedRow a.row a.line

theorem Visit.started : a.issue.start = a.clock.copy := a.line.action.symm

def Visit.word (u : DLayout.SharedInput B) : Stage → Nat
  | .rdma f => (u.bytes d).wire a.row f
  | .slot t => (u.bytes d).wire a.row t.field
  | .tile b => (u.bytes d).wire a.row (.x b)
  | .output f => (u.bytes d).value a.row f

variable (p : Posting v)
def Visit.writeAt : Stage → Event p
  | .rdma f => pack p a.issue f
  | .slot t => deposit p (p.done a.endAt) t.field
  | .tile b => store p a.endAt b
  | .output f => emit p a.endAt f

def Visit.readAt : Stage → Event p
  | .rdma f => load p a.issue f
  | .slot t => take p a.endAt t
  | .tile b => stage p a.endAt b
  | .output f => fetch p a.endAt f

theorem Visit.reserved : EveningC.Reuse.Reserved v d n a.row.item.point.channel
    a.row.item.source a.row.item.ticket a.row.item.token a.clock.pack := by
  have ord := a.line.ordered
  exact ⟨by omega,a.line.installation.pack,a.row.actual.member,a.row.actual.locate⟩

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
local notation "base" => _root_.W2.Stream.trace u.bytes cold p

theorem packTime (f : F) : (base).time (pack p a.issue f) = (2*a.clock.pack,1) :=
  congrArg EveningC.SerialCut.double (_root_.W2.Open.Landing.marked a.reserved f)

theorem commonLocation (b : Visit v d n) (t : Stage)
    (loc : cell a.row t = cell b.row t) :
    (base).addr (a.writeAt p t) = (base).addr (b.writeAt p t) := by
  cases t with
  | rdma f => exact congrArg (fun c => Sum.inl (d,c)) loc
  | slot t =>
    simp only [cell,Direct.Cell.nvl.injEq] at loc
    obtain ⟨ch,r,slot,_⟩ := loc
    change Sum.inr (Sum.inr (Sum.inl ((d,a.row.item.point.channel,a.row.r),
      a.row.item.point.index % 4,t.field))) =
      (Sum.inr (Sum.inr (Sum.inl ((d,b.row.item.point.channel,b.row.r),
        b.row.item.point.index % 4,t.field))) : _root_.W2.Stream.Place)
    rw [ch,r,slot]
  | tile b0 =>
    simp only [cell,Direct.Cell.tile.injEq] at loc
    obtain ⟨ch,r,_⟩ := loc
    change Sum.inr (Sum.inr (Sum.inr (Sum.inl ((d,a.row.item.point.channel,a.row.r),b0)))) =
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((d,b.row.item.point.channel,b.row.r),b0)))) :
        _root_.W2.Stream.Place)
    rw [ch,r]
  | output f =>
    have same := Direct.rowUnique f loc
    obtain ⟨x,i,l⟩ := a
    obtain ⟨y,j,r⟩ := b
    change x = y at same
    subst y
    rfl

theorem equalWrite (b : Visit v d n) (t : Stage)
    (loc : cell a.row t = cell b.row t) (same : ticket a.row t = ticket b.row t) :
    a.writeAt p t = b.writeAt p t := by
  have eq (rows : a.row = b.row) : a = b := by
    obtain ⟨x,i,l⟩ := a
    obtain ⟨y,j,r⟩ := b
    change x = y at rows
    subst y
    have tm := l.unique r
    subst j
    rfl
  cases t with
  | rdma f =>
    simp only [cell,Direct.Cell.rdma.injEq] at loc
    change a.row.item.ticket = b.row.item.ticket at same
    obtain ⟨ch,src,_,_⟩ := loc
    simp only [Visit.writeAt,pack,Visit.issue,issuedRow,ch,src,same]
  | slot t =>
    simp only [cell,Direct.Cell.nvl.injEq] at loc
    rw [eq (Direct.sameEntry loc.1 loc.2.1 same)]
  | tile w =>
    simp only [cell,Direct.Cell.tile.injEq] at loc
    rw [eq (Direct.sameEntry loc.1 loc.2.1 same)]
  | output f => rw [eq (Direct.rowUnique f loc)]

theorem nextTime (b : Visit v d n) (t : Stage)
    (loc : cell a.row t = cell b.row t) (lt : ticket a.row t < ticket b.row t) :
    prior base (a.readAt p t) (b.writeAt p t) := by
  cases t with
  | rdma f =>
    simp only [cell,Direct.Cell.rdma.injEq] at loc
    obtain ⟨ch,src,slot,_⟩ := loc
    have late := (a.line.rdmaReuse b.line ch src lt slot).1
    have ord := a.line.ordered
    change EveningC.SerialCut.lt (2*a.issue.start,0) ((base).time (pack p b.issue f))
    rw [packTime b p u cold f,a.started]
    exact .inl (by dsimp; omega)
  | slot t =>
    simp only [cell,Direct.Cell.nvl.injEq] at loc
    obtain ⟨ch,r,slot,_⟩ := loc
    have hit := a.endAt.reuse b.issue
      (show (d,a.row.item.point.channel,a.row.r) = (d,b.row.item.point.channel,b.row.r)
        by rw [ch,r]) lt slot
    have later := Nat.lt_of_lt_of_le hit (p.lower b.issue (p.done b.endAt).property)
    exact .inl (Nat.mul_lt_mul_of_pos_left later (by decide : 0 < 2))
  | tile w =>
    simp only [cell,Direct.Cell.tile.injEq] at loc
    obtain ⟨ch,r,_⟩ := loc
    exact _root_.W2.Stream.tileOrder a.endAt b.endAt
      (show (d,a.row.item.point.channel,a.row.r) = (d,b.row.item.point.channel,b.row.r)
        by rw [ch,r]) lt (Nat.le_refl _)
  | output _ => exact (Nat.lt_irrefl _ lt).elim

#assert_proof_axioms Visit.reserved
#assert_proof_axioms packTime
#assert_proof_axioms commonLocation
#assert_proof_axioms equalWrite
#assert_proof_axioms nextTime
#print axioms nextTime
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
