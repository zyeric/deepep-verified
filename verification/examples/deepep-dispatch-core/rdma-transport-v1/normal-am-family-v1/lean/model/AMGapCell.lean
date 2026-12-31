import AMLandingTarget

/-! Index each uncovered storage generation once, before choosing
a field. Neither payload nor posting occurs in the index type. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open EveningC.Reuse.Projection (Op)
open _root_.W2.Open.Landing (Ever)
open _root_.W2.Stream (Event Posting Issue fill pull)
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

inductive GapCell {B : Launch} (v : Pair.Trace B) where
  | landing (d c : D) (s : S) (q : Nat)
      (initial : q < 4) (reused : Ever v d c s (q+4)) (missing : ¬ Delivered v d c s q)
  | buffer (i j : Issue v)
      (same : i.owner = j.owner) (zero : i.j = 0) (one : j.j = 1) (missing : ¬ Deps.Served i)

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {x y z : Event p} {a b : GapCell v} {f g : F}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def firstCell : GapCell v → F → Event p
  | .landing d c s q _ _ _, f => reservedWord p d c s q f
  | .buffer i _ _ _ _ _, f => fill p i f

def nextCell : GapCell v → F → Event p
  | .landing d c s q _ _ _, f => reservedWord p d c s (q+4) f
  | .buffer _ j _ _ _ _, f => fill p j f

def Modes : GapCell v → F → Type
  | .landing d c s q _ _ _, f => Option (ReaderKey B d c s q f)
  | .buffer .., _ => Bool

noncomputable def targetCell : (cell : GapCell v) → (f : F) → Modes cell f → Event p
  | .landing _ _ _ _ _ later _, f => landingTarget cold p later f
  | .buffer i j _ _ _ _, f => fun (b : Bool) => if b then pull p i f else fill p j f

theorem cellGap (a : GapCell v) (f : F) :
    FirstGap sch (Used p) (firstCell p a f) (nextCell p a f) := by
  apply (gapAt_iff u cold p).mpr
  cases a with
  | landing d c s q small0 later miss => exact .landing d c s q f small0 later miss
  | buffer i j same zero one miss => exact .buffer i j f same zero one miss

theorem cell_iff :
    FirstGap sch (Used p) x y ↔
      ∃ a : GapCell v, ∃ f, x = firstCell p a f ∧ y = nextCell p a f := by
  constructor
  · intro h
    cases (gapAt_iff u cold p).mp h with
    | landing d c s q f small0 later miss =>
      exact ⟨.landing d c s q small0 later miss,f,rfl,rfl⟩
    | buffer i j f same zero one miss =>
      exact ⟨.buffer i j same zero one miss,f,rfl,rfl⟩
  rintro ⟨a,f,rfl,rfl⟩
  exact cellGap u cold p a f

theorem cellIdentity (eq : firstCell p a f = firstCell p b g) : a = b ∧ f = g := by
  cases a with
  | landing d c s q small0 later miss =>
    cases b with
    | buffer => cases eq
    | landing a e t k low high bad =>
      have key : (d,Op.put c s q f) = (a,Op.put e t k g) := Sum.inl.inj eq
      obtain ⟨dom,same⟩ := Prod.mk.inj key
      obtain ⟨chan,source,num,field⟩ := Op.put.inj same
      subst a e t k g
      exact ⟨rfl,rfl⟩
  | buffer i j same zero one miss =>
    cases b with
    | landing => cases eq
    | buffer k l other low high bad =>
      have key : (i,f) = (k,g) := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq))
      obtain ⟨owner,field⟩ := Prod.mk.inj key
      subst k g
      have next := j.key l (same.symm.trans other) (one.trans high.symm)
      subst l
      exact ⟨rfl,rfl⟩

theorem targetCellInjective (a : GapCell v) (f : F) {i j : Modes a f}
    (eq : targetCell cold p a f i = targetCell cold p a f j) : i = j := by
  cases a with
  | landing d c s q small0 later miss =>
    exact targetInjective cold p later f eq
  | buffer a b same zero one miss =>
    change Bool at i j
    cases i <;> cases j <;> first | rfl | cases eq

theorem targetCell_iff (a : GapCell v) (f : F) :
    ChoiceAt sch (firstCell p a f) (nextCell p a f) z ↔
      ∃ i, targetCell cold p a f i = z := by
  cases a with
  | landing d c s q small0 later miss =>
    exact target_iff u cold p (f := f) later
  | buffer a b same zero one miss =>
    have pair := (bufferNext u cold p same f).mpr (by omega)
    refine (bufferChoice_iff u cold p pair).trans ?_
    constructor
    · rintro (rfl|rfl)
      · exact ⟨false,rfl⟩
      exact ⟨true,rfl⟩
    rintro ⟨i,rfl⟩
    change Bool at i
    cases i
    · exact .inl rfl
    exact .inr rfl

theorem targetCellLaw (a : GapCell v) (f : F) (i : Modes a f) :
    ChoiceAt sch (firstCell p a f) (nextCell p a f) (targetCell cold p a f i) :=
  (targetCell_iff u cold p a f).mpr ⟨i,rfl⟩

#assert_proof_axioms cellGap
#assert_proof_axioms cell_iff
#assert_proof_axioms cellIdentity
#assert_proof_axioms targetCellInjective
#assert_proof_axioms targetCell_iff
#assert_proof_axioms targetCellLaw
#print axioms cellIdentity
#print axioms targetCell_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
