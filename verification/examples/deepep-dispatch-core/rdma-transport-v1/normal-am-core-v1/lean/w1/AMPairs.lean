import AMChannel

/-! The common location is given by the protocol cell, not recovered
from equality of stored bytes. In particular one landing store can
serve several different consumers. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (F)
open Direct (Row Stage cell ticket)
open EveningC (Read readOf)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Posting Event pack load)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
    (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    (a b : Visit v d n) (t : Stage)
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "rel" => ordered (program base) R

theorem readLogical (run : LocalRun u cold R X) :
    Read rel X (a.readAt p t) (a.writeAt p t) (a.word u t) := by
  cases t with
  | rdma f =>
    have r := run.reads (load p a.issue f)
      (_root_.W2.Stream.loadActive u.bytes cold p a.issue f)
    change Read rel X _ (pack p a.issue f) ((base).value (pack p a.issue f)) at r
    rw [_root_.W2.Stream.loadData] at r
    exact r
  | slot op => exact run.reads (a.readAt p (.slot op)) rfl
  | tile w => exact run.reads (a.readAt p (.tile w)) rfl
  | output f =>
    have r := run.reads (a.readAt p (.output f)) rfl
    change Read rel X _ (a.writeAt p (.output f)) (a.endAt.result u.bytes f) at r
    have eq : a.endAt.result u.bytes = (u.bytes d).value a.row := (u.bytes d).compute a.row
    rw [eq] at r
    exact r

theorem logicalPair (run : LocalRun u cold R X) (cover : Covers (program base) X.cause)
    (loc : cell a.row t = cell b.row t) :
    Generations rel X (a.readAt p t) (a.writeAt p t) (b.readAt p t) (b.writeAt p t)
      (ticket a.row t) (ticket b.row t) := by
  have l := readLogical u cold a t run
  have r := readLogical u cold b t run
  have addr := commonLocation a p u cold b t loc
  exact generations run.valid l r addr (equalWrite a p b t loc)
    (fun lt => cover _ _ ⟨nextTime a p u cold b t loc lt,
      l.same.symm.trans addr,.inr ⟨l.read,r.write⟩⟩)
    (fun gt => cover _ _ ⟨nextTime b p u cold a t loc.symm gt,
      r.same.symm.trans addr.symm,.inr ⟨r.read,l.write⟩⟩)

variable {u} (s : Source v n u)
local notation "dev" => s.g.p
local notation "m" => s.m d
local notation "exec" => s.g.x

theorem readDevice :
    Read dev exec ((m).read a.row t) ((m).writer a.row t) (a.word u t) := by
  have prov := s.provider d
  cases t with
  | rdma f =>
    have data := (prov.binding.prefix a.row).values
    exact readOf s.g.ok ((prov.memory.rdma f).reader a.row)
      (prov.ordered.supply a.row (.rdma f)) (data.source _) (data.rdma f)
  | slot op => exact (prov.passage a.row op).target
  | tile w => exact (prov.hidden a.row w).staged
  | output f => exact prov.answer a.row f

theorem writeDevice :
    (dev).address ((m).writer a.row t) = (m).addr (cell a.row t) := by
  have prov := s.provider d
  cases t with
  | rdma f => exact (prov.memory.rdma f).store a.row
  | slot op => exact (prov.memory.slot op).store a.row
  | tile w => exact (prov.memory.tile w).store a.row
  | output f => exact (prov.binding.prefix a.row).written f

theorem devicePair (loc : cell a.row t = cell b.row t) :
    Generations dev exec ((m).read a.row t) ((m).writer a.row t)
      ((m).read b.row t) ((m).writer b.row t) (ticket a.row t) (ticket b.row t) := by
  have prov := s.provider d
  refine generations s.g.ok (readDevice a t s) (readDevice b t s)
    ((writeDevice a t s).trans ((congrArg (m).addr loc).trans (writeDevice b t s).symm))
    ?_ (prov.ordered.recycle a.row b.row t loc) (prov.ordered.recycle b.row a.row t loc.symm)
  intro eq
  rw [Direct.Map.writer,Direct.Map.writer,loc,eq]

def Common : Prop :=
  Read rel X (a.readAt p t) (a.writeAt p t) (a.word u t) ∧
  Read dev exec ((m).read a.row t) ((m).writer a.row t) (a.word u t) ∧
  ∀ b : Visit v d n, cell a.row t = cell b.row t →
    Generations rel X (a.readAt p t) (a.writeAt p t) (b.readAt p t) (b.writeAt p t)
      (ticket a.row t) (ticket b.row t) ∧
    Generations dev exec ((m).read a.row t) ((m).writer a.row t)
      ((m).read b.row t) ((m).writer b.row t) (ticket a.row t) (ticket b.row t) ∧
    Agreement rel X dev exec (a.readAt p t) (a.writeAt p t) (b.readAt p t) (b.writeAt p t)
      ((m).read a.row t) ((m).writer a.row t) ((m).read b.row t) ((m).writer b.row t)

theorem common (g : Generates u cold p R) (ok : Consistent rel X) :
    Common (R := R) (X := X) cold a t s := by
  have run := (paths u cold g ok).1
  have cover : Covers (program base) X.cause :=
    fun i j step => (generated u cold g i j step).causal ok
  refine ⟨readLogical u cold a t run,readDevice a t s,?_⟩
  intro y loc
  have l := logicalPair u cold a y t run cover loc
  have r := devicePair a y t s loc
  exact ⟨l,r,l.compare r⟩

#assert_proof_axioms readLogical
#assert_proof_axioms logicalPair
#assert_proof_axioms readDevice
#assert_proof_axioms writeDevice
#assert_proof_axioms devicePair
#assert_proof_axioms common
#print axioms common
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
