import AMMandatory

/-! Detour around an unused replica after removing its incoming
order edge. A distinct same-time reader
of the same cell can stand in as an internal vertex of a basis path.
The program still has the original event space and access types. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open EveningC.SerialCut (program prior)
open _root_.W2.Stream (Event Posting)
open _root_.W2.Open (Intervals)
open Reuse (dropPair)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

section
variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {i j k l r c : E} {R : E → E → Prop}

def Alike (s : EveningC.SerialCut.Schedule E A) (i j : E) :=
  s.access i = s.access j ∧ s.addr i = s.addr j ∧ s.time i = s.time j

theorem alikeConflict (x : Alike s i k) (y : Alike s j l) :
    localOrder (program s) i j ↔ localOrder (program s) k l := by
  simp only [localOrder,conflict,program,prior,x.1,x.2.1,x.2.2,y.1,y.2.1,y.2.2]

theorem alikeBasis (x : Alike s i k) (y : Alike s j l) (key : basis (program s) i j) :
    basis (program s) k l := by
  refine ⟨(alikeConflict x y).mp key.1,?_⟩
  rintro ⟨z,left,right⟩
  have id : Alike s z z := ⟨rfl,rfl,rfl⟩
  exact key.2 ⟨z,(alikeConflict x id).mpr left,(alikeConflict id y).mpr right⟩

theorem mapBasis (f : E → E) (keep : ∀ i j, basis (program s) i j → R (f i) (f j))
    (path : Chain (basis (program s)) i j) : Chain R (f i) (f j) := by
  induction path with
  | edge h => exact .edge (keep _ _ h)
  | join _ _ left right => exact .join left right

theorem redirectBasis (rank : Ranked (program s)) (same : Alike s r c) (ne : c ≠ r)
    (keep : ∀ x y, basis (program s) x y → x ≠ r → y ≠ r → R x y)
    (pair : localOrder (program s) i j) (left : i ≠ r) (right : j ≠ r) :
    Chain R i j := by
  classical
  let f (x : E) := if x = r then c else x
  have distinct (x) : f x ≠ r := by
    by_cases h : x = r
    · rw [show f x = c from ite_eq_left h]
      exact ne
    rw [show f x = x from ite_eq_right h]
    exact h
  have similar (x) : Alike s x (f x) := by
    by_cases h : x = r
    · subst x
      rw [show f r = c from ite_eq_left rfl]
      exact same
    rw [show f x = x from ite_eq_right h]
    exact ⟨rfl,rfl,rfl⟩
  have step : ∀ x y, basis (program s) x y → R (f x) (f y) :=
    fun x y h => keep _ _ (alikeBasis (similar x) (similar y) h) (distinct x) (distinct y)
  have path := mapBasis (s := s) f step (basis_closes (Clocked.serial s) rank i j pair)
  rw [show f i = i from ite_eq_right left,show f j = j from ite_eq_right right] at path
  exact path

theorem afterBasis (keep : ∀ x y, basis (program s) x y → y ≠ r → R x y)
    (path : Chain (basis (program s)) i j) (from0 : i = r ∨ prior s r i) :
    Chain R i j := by
  induction path with
  | @edge x y h =>
    refine .edge (keep _ _ h ?_)
    intro eq
    have before : prior s x y := h.1.1
    rw [eq] at before
    rcases from0 with same|early
    · rw [same] at before
      exact EveningC.SerialCut.irrefl _ before
    exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans early before)
  | join first _ left right =>
    have before := first.clock (s := s) (fun _ _ h => h.1.1)
    apply Chain.join (left from0)
    apply right
    rcases from0 with same|early
    · rw [same] at before
      exact .inr before
    exact .inr (EveningC.SerialCut.trans early before)

theorem exceptReplica (rank : Ranked (program s)) (same : Alike s r c) (ne : c ≠ r)
    (keep : ∀ x y, basis (program s) x y → y ≠ r → R x y)
    (pair : localOrder (program s) i j) (right : j ≠ r) : Chain R i j := by
  by_cases left : i = r
  · exact afterBasis keep (basis_closes (Clocked.serial s) rank i j pair) (.inl left)
  exact redirectBasis rank same ne (fun x y h _ miss => keep x y h miss) pair left right

theorem notWriter (rd : s.access r = .read) (wr : s.access i = .write) : i ≠ r := by
  rintro rfl
  rw [rd] at wr
  contradiction

theorem otherGuard (span : Intervals s) (rd : s.access r = .read)
    (rest : ∀ x y, localOrder (program s) x y → y ≠ r → Chain R x y)
    (read : s.access i = .read) (diff : i ≠ r) : ReadGuard s R i := by
  have h := span.spans i read
  exact ⟨rest _ _ ⟨h.supply,h.alias,.inl ⟨h.writer,.inl read⟩⟩ diff,
    fun w wr eq early => rest w _ ⟨early,eq.trans h.alias.symm,.inl ⟨wr,.inr h.writer⟩⟩
      (notWriter rd h.writer),
    fun w wr eq late => rest i w ⟨late,eq.symm,.inr ⟨read,wr⟩⟩ (notWriter rd wr)⟩

end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {i j r c : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem servedType (h : ServedEdge p i j) : Used p i ∧ (sch).access j = .write := by
  obtain ⟨edge,demand⟩ := h
  cases edge with
  | input a f =>
    obtain ⟨e,rfl⟩ := (Deps.input_iff p a f).mp demand
    exact ⟨.input e f,rfl⟩
  | post x f =>
    obtain ⟨e,eq⟩ := (Deps.post_iff p x f).mp demand
    rw [← eq]
    exact ⟨.buffer e f,rfl⟩
  | save e w => exact ⟨.peer e (.x w) (.x w) (.inr ⟨w,rfl,rfl⟩),rfl⟩
  | arg e w => exact ⟨.tile e w,rfl⟩
  | scalar e t f hit => exact ⟨.peer e t f (.inl hit),rfl⟩

def absentSource (r : Event p) := dropPair (servedSteps u cold p) ((sch).fromWrite r) r

theorem absentSub (r : Event p) : ∀ x y, absentSource u cold p r x y → flow u cold p x y :=
  fun x y h => inFlow u cold p x y (servedSub u cold p x y h.1)

theorem noIncoming (rd : (sch).access r = .read) (x : Event p) :
    ¬ Chain (absentSource u cold p r) x r := by
  have none : ∀ y, ¬ absentSource u cold p r y r := by
    rintro y ⟨(key|d),avoid⟩
    · exact avoid ((basis_source (_root_.W2.Stream.spans u.bytes cold p) rd).mp key) rfl
    exact notWriter rd (servedType u cold p d).2 rfl
  intro path
  rcases path.last with edge | ⟨_,_,edge⟩ <;> exact none _ edge

theorem othersReach (same : Alike sch r c) (ne : c ≠ r) :
    ∀ x y, localOrder (program sch) x y → y ≠ r → Chain (absentSource u cold p r) x y :=
  fun _ _ h miss => exceptReplica (R := absentSource u cold p r)
    (trace_ranked u.bytes cold p) same ne
    (fun _ _ key skip => ⟨.inl key,fun _ => skip⟩) h miss

theorem ignoreTwin (rd : (sch).access r = .read) (unused : ¬ Used p r)
    (same : Alike sch r c) (ne : c ≠ r) : Guarantees u cold p (absentSource u cold p r) := by
  apply (universalResults u cold p (absentSub u cold p r)).mpr
  refine ⟨?_,fun _ _ d => ⟨.inr d,fun _ => notWriter rd (servedType u cold p d).2⟩⟩
  intro x used
  apply otherGuard (_root_.W2.Stream.spans u.bytes cold p) rd (othersReach u cold p same ne)
    (usedRead u cold p used)
  rintro rfl
  exact unused used

#assert_proof_axioms alikeConflict
#assert_proof_axioms alikeBasis
#assert_proof_axioms mapBasis
#assert_proof_axioms redirectBasis
#assert_proof_axioms afterBasis
#assert_proof_axioms exceptReplica
#assert_proof_axioms notWriter
#assert_proof_axioms otherGuard
#assert_proof_axioms servedType
#assert_proof_axioms absentSub
#assert_proof_axioms noIncoming
#assert_proof_axioms othersReach
#assert_proof_axioms ignoreTwin
#print axioms ignoreTwin
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
