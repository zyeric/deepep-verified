import AMDepCases
import AMOpenDevice

/-! The order needed by completed receipts is strictly sensitive to
which tickets end. It coincides with the essential order exactly when
every issued ticket has a receiver somewhere on this same trace. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open CommVerify.EventGraph (Consistent)
open CommVerify.DeepEP.Normal (Use F XWord)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue Ended load fill pull deposit)
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {a b : Event p}
    {e : Ended v} {t : Use} {w : XWord} {f : F}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def Served (i : Issue v) := ∃ e : Ended v, e.issue = i

theorem fillTicket (h : Need p e t w f a b) (i : Issue v) (g : F) (eq : b = fill p i g) :
    e.issue = i := by
  cases h with
  | input =>
    have pair : (e.issue,t.field) = (i,g) :=
      Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq))
    exact (Prod.mk.inj pair).1
  | _ => cases eq

theorem depositTicket (h : Need p e t w f a b) (x : p.Written) (g : F)
    (eq : b = deposit p x g) : e.issue = x.val := by
  cases h with
  | post =>
    have pair : (p.done e,t.field) = (x,g) :=
      Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))
    exact congrArg Subtype.val (Prod.mk.inj pair).1
  | _ => cases eq

theorem input_iff (i : Issue v) (g : F) :
    Demand p (load p i g) (fill p i g) ↔ Served i := by
  constructor
  · rintro ⟨q,a,b,c,h⟩
    exact ⟨q,fillTicket p h i g rfl⟩
  rintro ⟨q,rfl⟩
  obtain ⟨a,rfl⟩ := Cross.fields g
  exact ⟨q,a,0,.x 0,.input⟩

theorem post_iff (x : p.Written) (g : F) :
    Demand p (pull p x.val g) (deposit p x g) ↔ Served x.val := by
  constructor
  · rintro ⟨q,a,b,c,h⟩
    exact ⟨q,depositTicket p h x g rfl⟩
  rintro ⟨q,hit⟩
  have eq : p.done q = x := Subtype.ext hit
  rw [← eq]
  obtain ⟨a,rfl⟩ := Cross.fields g
  exact ⟨q,a,0,.x 0,.post⟩

def receiptOrder (i j : Event p) := basis (program sch) i j ∨ Demand p i j

theorem receiptSub (edge : receiptOrder u cold p a b) : essential u cold p a b := by
  rcases edge with loc|⟨q,m,n,g,key⟩
  · exact basic u cold p loc
  exact (needKey u cold p key).2

theorem receiptMinimal (sub : ∀ i j, R i j → flow u cold p i j) :
    ((∀ i j, basis (program sch) i j → R i j) ∧
      (∀ Y, Consistent (ordered (program sch) R) Y → Paths u cold R Y)) ↔
    ∀ i j, receiptOrder u cold p i j → R i j := by
  constructor
  · rintro ⟨key,all⟩ i j edge
    exact edge.elim (key i j) ((universalPaths u cold p sub key).mp all i j)
  intro kept
  have key : ∀ i j, basis (program sch) i j → R i j := fun i j h => kept i j (.inl h)
  exact ⟨key,(universalPaths u cold p sub key).mpr (fun i j h => kept i j (.inr h))⟩

theorem receipt_iff : receiptOrder u cold p = essential u cold p ↔
    ∀ i : Issue v, Served i := by
  constructor
  · intro eq i
    have hit := essential_input u cold p i (.x 0)
    rw [← eq] at hit
    rcases hit with loc|d
    · exact ((depActive u cold p (.input i (.x 0))).2.2 loc.1.2.1).elim
    exact (input_iff p i (.x 0)).mp d
  intro served
  funext i j
  apply propext
  refine ⟨receiptSub u cold p,?_⟩
  rintro ⟨(loc|d),keep⟩
  · exact .inl loc
  apply Or.inr
  cases d with
  | input q g => exact (input_iff p q g).mpr (served q)
  | post x g => exact (post_iff p x g).mpr (served x.val)
  | save q m => exact ⟨q,.x m,m,.x m,.save⟩
  | arg q m g => exact ⟨q,.x m,m,g,.arg⟩
  | operand q a g =>
    refine ⟨q,a,0,g,.operand ?_⟩
    intro m eq
    subst a
    exact keep ⟨q,m,g,rfl,rfl⟩

include cold in
theorem servedAt {m : Nat} (done : v.Finished m) (i : Issue v) :
    ∃ q : Ended v, q.issue = i ∧ q.last < m := by
  have same : Viability.PairedSame v v (i.start + 1) := ⟨rfl,fun _ _ => rfl⟩
  have row := Cross.actual same done i (Nat.lt_succ_self _)
  exact (i.atEnd cold m).mp row.consumed

theorem finished {m : Nat} (done : v.Finished m) :
    receiptOrder u cold p = essential u cold p := by
  apply (receipt_iff u cold p).mpr
  intro i
  obtain ⟨q,hit,_⟩ := servedAt cold done i
  exact ⟨q,hit⟩

#assert_proof_axioms fillTicket
#assert_proof_axioms depositTicket
#assert_proof_axioms input_iff
#assert_proof_axioms post_iff
#assert_proof_axioms receiptSub
#assert_proof_axioms receiptMinimal
#assert_proof_axioms receipt_iff
#assert_proof_axioms servedAt
#assert_proof_axioms finished
#print axioms receipt_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
