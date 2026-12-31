import AMGapClosed
import ECReserved

/-! The logical landing writer enters on reservation. A later
reservation of the same slot forces a real read of each earlier
word even on a permanently stalled trace. The read need not be
selected by the completed output observation. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open EveningC.SerialCut (prior)
open EveningC.Reuse.Projection (Op earlierUsed)
open _root_.W2.Open.Landing (Ever)
open _root_.W2.Stream (Event Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {d c : D} {s : S} {q k : Nat} {f : F} {x : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def reservedWord (d c : D) (s : S) (q : Nat) (f : F) : Event p :=
  .inl (d,.put c s q f)

theorem landingWrite :
    (sch).access (reservedWord p d c s q f) = .write ↔ Ever v d c s q := by
  change _root_.W2.Open.Landing.access v d (.put c s q f) = .write ↔ _
  rw [_root_.W2.Open.Landing.access]
  split
  · rename_i yes
    exact ⟨fun _ => yes,fun _ => rfl⟩
  rename_i no
  exact ⟨(fun bad => by cases bad),fun yes => (no yes).elim⟩

theorem landingOp (a : D) (op : Op) (wr : (sch).access (.inl (a,op)) = .write) :
    ∃ c s q f, op = .put c s q f := by
  change _root_.W2.Open.Landing.access v a op = .write at wr
  cases op with
  | put ch src j g => exact ⟨ch,src,j,g,rfl⟩
  | get =>
    rw [_root_.W2.Open.Landing.access] at wr
    split at wr <;> contradiction
  | port => contradiction

theorem landingWriter (wr : (sch).access x = .write)
    (loc : (sch).addr (reservedWord p d c s q f) = (sch).addr x) :
    ∃ t, Ever v d c s t ∧ q%4 = t%4 ∧ x = reservedWord p d c s t f := by
  rcases x with ⟨a,op⟩|rest
  · obtain ⟨ch,src,t,g,rfl⟩ := landingOp u cold p a op wr
    have eq : (d,Direct.Cell.rdma c s (q%4) f) =
        (a,Direct.Cell.rdma ch src (t%4) g) := Sum.inl.inj loc
    obtain ⟨dom,cell⟩ := Prod.mk.inj eq
    obtain ⟨chan,source,slot,field⟩ := Direct.Cell.rdma.inj cell
    subst a ch src g
    exact ⟨t,(landingWrite u cold p (d := d) (c := c) (s := s) (q := t) (f := f)).mp wr,
      slot,rfl⟩
  cases loc

theorem landingPlace (d c : D) (s : S) (f : F) (slot : q%4 = k%4) :
    (sch).addr (reservedWord p d c s q f) = (sch).addr (reservedWord p d c s k f) :=
  congrArg Sum.inl (congrArg (fun a => (d,Direct.Cell.rdma c s a f)) slot)

theorem earlierLanding (later : Ever v d c s k) (less : q < k)
    (slot : q%4 = k%4) (g : F) :
    Ever v d c s q ∧ prior sch (reservedWord p d c s q g) (reservedWord p d c s k g) ∧
      Supplies sch (fun r => (sch).access r = .read) (reservedWord p d c s q g) := by
  obtain ⟨n,has⟩ := later
  obtain ⟨r,op,i,touch⟩ := earlierUsed cold has less slot g
  obtain ⟨t,j,pack⟩ := has
  let z : Event p := .inl (d,.get c s r q op i g)
  have rd : (sch).access z = .read := by
    change _root_.W2.Open.Landing.access v d (.get c s r q op i g) = .read
    rw [_root_.W2.Open.Landing.access,ite_eq_left ⟨touch.1,touch.2.2⟩]
  have read := (_root_.W2.Stream.spans u.bytes cold p).spans z rd
  have when0 : (sch).time (reservedWord p d c s k g) = (2*j,1) :=
    congrArg EveningC.SerialCut.double (_root_.W2.Open.Landing.marked pack g)
  have before : prior sch z (reservedWord p d c s k g) := by
    left
    rw [when0]
    exact Nat.mul_lt_mul_of_pos_left (EveningC.Reuse.Projection.before cold touch pack less slot)
      (by decide : 0 < 2)
  exact ⟨(landingWrite u cold p (d := d) (c := c) (s := s) (q := q) (f := g)).mp read.writer,
    EveningC.SerialCut.trans read.supply before,⟨z,rd,rfl⟩⟩

theorem landingIndex (old : Ever v d c s q) (new : Ever v d c s k)
    (slot : q%4 = k%4) (g : F) :
    prior sch (reservedWord p d c s q g) (reservedWord p d c s k g) ↔ q < k := by
  refine ⟨?_,fun lt => (earlierLanding u cold p new lt slot g).2.1⟩
  intro step
  rcases Nat.lt_trichotomy q k with lt|same|gt
  · exact lt
  · subst k
    exact (EveningC.SerialCut.irrefl _ step).elim
  have reverse := (earlierLanding u cold p old gt slot.symm g).2.1
  exact (EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans step reverse)).elim

#assert_proof_axioms landingWrite
#assert_proof_axioms landingOp
#assert_proof_axioms landingWriter
#assert_proof_axioms landingPlace
#assert_proof_axioms earlierLanding
#assert_proof_axioms landingIndex
#print axioms earlierLanding
#print axioms landingIndex
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
