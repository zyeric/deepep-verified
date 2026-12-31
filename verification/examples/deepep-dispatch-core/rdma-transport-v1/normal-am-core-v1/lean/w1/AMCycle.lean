import AMPort

/-! Moving between uses of a common NVL field preserves its store identity.
The readers can be distinct, including replicated metadata loads. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open Direct (Stage cell ticket)
open EveningC.SerialCut (prior)
open _root_.W2.Stream (Posting)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def Key.cellId : Key → Option Direct.Cell
  | .rdma _ c src j f => some (.rdma c src j f)
  | .buffer .. => none
  | .nvl _ c r j f => some (.nvl c r j f)
  | .tile _ c r w => some (.tile c r w)
  | .output _ r j f => some (.output r j f)

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    (p : Posting v) (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (s : Source v n u) (a b : Visit v d n)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem cellId (t : Stage) : (a.name t).cellId = some (cell a.row t) := by
  cases t <;> rfl

theorem commonStage (t t' : Stage) (eq : a.name t = b.name t') :
    cell a.row t = cell b.row t ∧ ticket b.row t = ticket b.row t' ∧
    b.writeAt p t = b.writeAt p t' ∧
    (s.m d).writer b.row t = (s.m d).writer b.row t' := by
  have same := Option.some.inj ((cellId a t).symm.trans
    ((congrArg Key.cellId eq).trans (cellId b t')))
  cases t <;> cases t' <;> simp only [cell,Direct.Cell.rdma.injEq,
    Direct.Cell.nvl.injEq,Direct.Cell.tile.injEq,Direct.Cell.output.injEq,
    reduceCtorEq] at same
  all_goals try contradiction
  case rdma.rdma => obtain ⟨_,_,_,rfl⟩ := same; exact ⟨Option.some.inj
    ((cellId a _).symm.trans ((congrArg Key.cellId eq).trans (cellId b _))),rfl,rfl,rfl⟩
  case slot.slot t t' =>
    have field := same.2.2.2
    have c : cell a.row (.slot t) = cell b.row (.slot t) := by
      simp only [cell,same.1,same.2.1,same.2.2.1]
    refine ⟨c,rfl,?_,?_⟩
    · simp only [Visit.writeAt,field]
    · simp only [Direct.Map.writer,cell,ticket,field]
  case tile.tile => obtain ⟨_,_,rfl⟩ := same; exact ⟨Option.some.inj
    ((cellId a _).symm.trans ((congrArg Key.cellId eq).trans (cellId b _))),rfl,rfl,rfl⟩
  case output.output => obtain ⟨_,_,rfl⟩ := same; exact ⟨Option.some.inj
    ((cellId a _).symm.trans ((congrArg Key.cellId eq).trans (cellId b _))),rfl,rfl,rfl⟩

namespace Port
variable (x y : Port v n)

def Advances : Prop :=
  (x.gen = y.gen → x.wr p = y.wr p ∧ x.write s = y.write s) ∧
  (x.gen < y.gen → prior sch (x.rd p) (y.wr p) ∧ s.g.x.cause (x.read s) (y.write s))

theorem mainStage (t t' : Stage) (same : a.name t = b.name t') :
    Advances p u cold s ⟨d,a,.data t⟩ ⟨d,b,.data t'⟩ := by
  obtain ⟨loc,idx,wr0,wr1⟩ := commonStage p u s a b t t' same
  constructor
  · intro eq
    have num : ticket a.row t = ticket b.row t := Eq.trans eq idx.symm
    refine ⟨(equalWrite a p b t loc num).trans wr0,Eq.trans ?_ wr1⟩
    change (s.m d).writer a.row t = (s.m d).writer b.row t
    rw [Direct.Map.writer,Direct.Map.writer,loc,num]
  intro lt
  have less := Nat.lt_of_lt_of_eq lt idx.symm
  change prior sch (a.readAt p t) (b.writeAt p t') ∧
    s.g.x.cause ((s.m d).read a.row t) ((s.m d).writer b.row t')
  rw [← wr0,← wr1]
  exact ⟨nextTime a p u cold b t loc less,(s.provider d).ordered.recycle a.row b.row t loc less⟩

theorem workStage (f g : F) (same : a.privateName f = b.privateName g) :
    Advances p u cold s ⟨d,a,.work f⟩ ⟨d,b,.work g⟩ := by
  obtain ⟨_,ch,r,rfl⟩ := Channel.Key.buffer.inj same
  have own : a.issue.owner = b.issue.owner := by
    change (d,a.row.item.point.channel,a.row.r) = (d,b.row.item.point.channel,b.row.r)
    rw [ch,r]
  constructor
  · intro eq
    exact ⟨congrArg (fun i => _root_.W2.Stream.fill p i f) (a.issue.key b.issue own eq),
      congrArg (fun x => s.write d x f) (Direct.sameEntry ch r eq)⟩
  intro lt
  exact ⟨.inl (Nat.mul_lt_mul_of_pos_left (a.issue.before b.issue own lt) (by decide : 0 < 2)),
    (s.provider d).flight.reuse ⟨ch,r⟩ lt f⟩

theorem advances (same : x.name = y.name) : Advances p u cold s x y := by
  have dd := x.owner.symm.trans ((congrArg Key.dest same).trans y.owner)
  obtain ⟨d,a,l⟩ := x
  obtain ⟨d',b,k⟩ := y
  change d = d' at dd
  subst d'
  cases l with
  | data t =>
    cases k with
    | data t' => exact mainStage p u cold s a b t t' same
    | work f => cases t <;> contradiction
  | work f =>
    cases k with
    | data t => cases t <;> contradiction
    | work g => exact workStage p u cold s a b f g same

#assert_proof_axioms mainStage
#assert_proof_axioms workStage
#assert_proof_axioms advances
#print axioms advances
end Port
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
