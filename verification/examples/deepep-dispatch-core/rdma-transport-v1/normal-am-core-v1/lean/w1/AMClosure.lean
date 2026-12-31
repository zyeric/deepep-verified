import AMBasis
import AMTime

/-! What must a PO guarantee if there is no restriction on extra causes?
For schedules with the local conflicts already covered by paths, a
chronological path across each control cut is both necessary and sufficient.
We use no linear-extension theorem or finiteness of the carrier. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Program Execution Consistent Communication)
open EveningC.SerialCut (Schedule program execution prior)
open _root_.W2.Stream (active date byCut)
open _root_.W2.Mask (Family)
set_option maxHeartbeats 4000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {E A : Type} {s : Schedule E A} {R T : E → E → Prop} {i j x y : E}

theorem Chain.clock (path : Chain R i j) (sub : ∀ a b, R a b → prior s a b) :
    prior s i j := by
  induction path with
  | edge e => exact sub _ _ e
  | join _ _ l r => exact EveningC.SerialCut.trans l r

/-- Add the cause y → x plus everything forced by transitivity. -/
def insert (R : E → E → Prop) (y x i j : E) :=
  Chain R i j ∨ ((i = y ∨ Chain R i y) ∧ (j = x ∨ Chain R x j))

theorem insert_trans {k : E}
    (a : insert R y x i j) (b : insert R y x j k) : insert R y x i k := by
  rcases a with a|⟨u,v⟩ <;> rcases b with b|⟨w,z⟩
  · exact .inl (.join a b)
  · refine .inr ⟨.inr ?_,z⟩
    rcases w with rfl|c
    · exact a
    exact .join a c
  · refine .inr ⟨u,.inr ?_⟩
    rcases v with rfl|c
    · exact b
    exact .join c b
  exact .inr ⟨u,z⟩

theorem insert_irrefl (sub : ∀ a b, R a b → prior s a b)
    (ne : x ≠ y) (miss : ¬ Chain R x y) (a) : ¬ insert R y x a a := by
  rintro (cyc | ⟨p,q⟩)
  · exact EveningC.SerialCut.irrefl _ (cyc.clock sub)
  rcases p with rfl|p <;> rcases q with rfl|q
  · exact ne rfl
  · exact miss q
  · exact miss p
  exact miss (.join q p)

/-- The canonical co, RF and FR all go forward along local conflicts.
Hence any strict transitive extension of those conflicts suffices. -/
theorem extend (h : _root_.W2.Open.Intervals s)
    (po : ∀ a b, R a b → T a b) (cover : Covers (program s) T)
    (trans : ∀ {a b c}, T a b → T b c → T a c) (irr : ∀ a, ¬ T a a) :
    Consistent (ordered (program s) R) (recause (execution s) T) := by
  apply revise (P := program s) (R := (program s).programOrder) h.consistent po
    (fun _ _ rel _ _ => rel.elim) trans irr
  intro a b edge con
  have reverse (p : prior s b a) (c : conflict (program s) b a) : False :=
    irr a (trans edge (cover b a ⟨p,c⟩))
  obtain ⟨loc,pair⟩ := con
  change s.addr a = s.addr b at loc
  change prior s a b
  rcases pair with ⟨wa,rb|wb⟩ | ⟨ra,wb⟩
  · have y0 := h.spans b rb
    rcases y0.separated a wa loc with eq | before | after
    · rw [eq]; exact y0.supply
    · exact EveningC.SerialCut.trans before y0.supply
    exact (reverse after ⟨loc.symm,.inr ⟨rb,wa⟩⟩).elim
  · have ne : a ≠ b := by rintro rfl; exact irr a edge
    rcases h.ordered a b wa wb loc ne with before|after
    · exact before
    exact (reverse after ⟨loc.symm,.inl ⟨wb,.inr wa⟩⟩).elim
  have y0 := h.spans a ra
  have bad : prior s b a → False := fun before =>
    reverse before ⟨loc.symm,.inl ⟨wb,.inl ra⟩⟩
  rcases y0.separated b wb loc.symm with eq | before | after
  · exact (bad (eq.symm ▸ y0.supply)).elim
  · exact (bad (EveningC.SerialCut.trans before y0.supply)).elim
  exact after

def least (s : Schedule E A) (R : E → E → Prop) := recause (execution s) (Chain R)

theorem least_ok (h : _root_.W2.Open.Intervals s) (sub : ∀ a b, R a b → prior s a b)
    (cover : Covers (program s) (Chain R)) :
    Consistent (ordered (program s) R) (least s R) :=
  extend h (fun _ _ e => .edge e) cover (fun a b => .join a b)
    (fun _ loop => EveningC.SerialCut.irrefl _ (loop.clock sub))

theorem least_time (sub : ∀ a b, R a b → prior s a b) : NoBack s (least s R) := by
  intro a b _ _ p
  have t := Chain.clock p sub
  unfold prior EveningC.SerialCut.lt at t
  unfold stamp
  omega

theorem inverted (h : _root_.W2.Open.Intervals s)
    (sub : ∀ a b, R a b → prior s a b) (cover : Covers (program s) (Chain R))
    (ne : x ≠ y) (miss : ¬ Chain R x y) :
    Consistent (ordered (program s) R) (recause (execution s) (insert R y x)) ∧
      insert R y x y x :=
  ⟨extend h (fun _ _ e => .inl (.edge e)) (fun a b e => .inl (cover a b e))
    (insert_trans) (insert_irrefl sub ne miss),.inr ⟨.inl rfl,.inl rfl⟩⟩

theorem forcedCause (h : _root_.W2.Open.Intervals s)
    (sub : ∀ a b, R a b → prior s a b) (cover : Covers (program s) (Chain R)) :
    (∀ X, Consistent (ordered (program s) R) X → X.cause x y) ↔ Chain R x y :=
  ⟨fun every => every _ (least_ok h sub cover),fun path _ ok => path.causal ok⟩

def Across (s : Schedule E A) (R : E → E → Prop) :=
  ∀ x y, active s x → active s y → stamp s x < stamp s y → Chain R x y

theorem across_iff (h : _root_.W2.Open.Intervals s)
    (sub : ∀ a b, R a b → prior s a b) (cover : Covers (program s) (Chain R)) :
    (∀ X, Consistent (ordered (program s) R) X → NoBack s X) ↔ Across s R := by
  constructor
  · intro all a b x0 y0 lt
    apply Classical.byContradiction
    intro miss
    have ne : a ≠ b := by rintro rfl; exact Nat.lt_irrefl _ lt
    obtain ⟨ok,rev⟩ := inverted h sub cover ne miss
    exact Nat.not_le_of_lt lt (all _ ok b a y0 x0 rev)
  intro spans X ok a b x0 y0 edge
  exact Nat.le_of_not_lt fun lt => ok.causeIrrefl a (ok.causeTrans edge
    ((spans b a y0 x0 lt).causal ok))

theorem allCalendars (h : _root_.W2.Open.Intervals s)
    (sub : ∀ a b, R a b → prior s a b) (cover : Covers (program s) (Chain R)) :
    (∀ X, Consistent (ordered (program s) R) X →
      ∃ seen, Family (maskP (ordered (program s) R) (active s)) (maskX X (active s))
        (date s) seen) ↔ Across s R := by
  rw [← across_iff h sub cover]
  constructor
  · exact fun all X ok => ((anyCalendar ok (s := s) rfl).mp (all X ok)).2
  intro all X ok
  apply (anyCalendar ok (s := s) rfl).mpr
  refine ⟨?_,all X ok⟩
  intro r rd
  have aux := restore_cause (Clocked.serial s) (fun i j c => (cover i j c).causal ok) ok
  have eq : X.readsFrom r = s.fromWrite r := (h.fixed aux rd).1
  rw [eq]
  have t := (h.spans r rd).supply
  unfold prior EveningC.SerialCut.lt at t
  unfold stamp
  omega

#assert_proof_axioms Chain.clock
#assert_proof_axioms insert_trans
#assert_proof_axioms insert_irrefl
#assert_proof_axioms extend
#assert_proof_axioms least_ok
#assert_proof_axioms least_time
#assert_proof_axioms inverted
#assert_proof_axioms forcedCause
#assert_proof_axioms across_iff
#assert_proof_axioms allCalendars
#print axioms allCalendars
end Q1.Progress.Output.Dispatch.Late.Night.AM
