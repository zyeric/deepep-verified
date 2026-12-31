import AMGapGrid

/-! There are at most 32 landing cells and 32 private buffers.
The code for an alternative is direct, or a reader and a kind bit.
Only the mask needs the kind bit. These are upper bounds on choices,
not an estimate of the cost of implementing an order. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open ForwardCredit (Use)
open _root_.W2.Stream (Owner Issue)
open scoped Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

variable {B : Launch} {v : Pair.Trace B} {a b : GapCell v}
    {d c : D} {s : S} {q : Nat} {f : F}

abbrev CellCode := (D × D × S × Fin 4) ⊕ Owner
abbrev PickCode := Option (R × Bool)

def cellCode : GapCell v → CellCode
  | .landing d c s q small0 _ _ => .inl (d,c,s,⟨q,small0⟩)
  | .buffer i _ _ _ _ _ => .inr i.owner

theorem cellCodeInjective (eq : cellCode a = cellCode b) : a = b := by
  cases a with
  | landing d c s q small0 later miss =>
    cases b with
    | buffer => cases eq
    | landing a e t k low high bad =>
      have key : (d,c,s,(⟨q,small0⟩ : Fin 4)) = (a,e,t,(⟨k,low⟩ : Fin 4)) := Sum.inl.inj eq
      simp only [Prod.mk.injEq] at key
      obtain ⟨rfl,rfl,rfl,slot⟩ := key
      have num : q = k := congrArg Fin.val slot
      subst k
      rfl
  | buffer i j same zero one miss =>
    cases b with
    | landing => cases eq
    | buffer k l other low high bad =>
      have own : i.owner = k.owner := Sum.inr.inj eq
      have fst := i.key k own (zero.trans low.symm)
      have snd := j.key l (same.symm.trans (own.trans other)) (one.trans high.symm)
      subst k l
      rfl

def kindBit : Use → Bool
  | .copy => true
  | _ => false

def readerCode (a : ReaderKey B d c s q f) : R × Bool :=
  (a.val.1,kindBit a.val.2)

theorem readerCodeInjective {a b : ReaderKey B d c s q f}
    (eq : readerCode a = readerCode b) : a = b := by
  rcases a with ⟨⟨r,o⟩,_,left⟩
  rcases b with ⟨⟨t,l⟩,_,right⟩
  change (r,kindBit o) = (t,kindBit l) at eq
  obtain ⟨rfl,bits⟩ := Prod.mk.inj eq
  change EveningC.Reuse.ReadsWord o f at left
  change EveningC.Reuse.ReadsWord l f at right
  rcases left with rfl|⟨rfl,_⟩ <;> rcases right with rfl|⟨rfl,_⟩ <;> first | rfl | cases bits

def modeCode : (a : GapCell v) → (f : F) → Modes a f → PickCode
  | .landing d c s q _ _ _, f =>
    fun key : Option (ReaderKey B d c s q f) => key.map readerCode
  | .buffer .., _ => fun bit : Bool => if bit then some (0,true) else none

theorem modeCodeInjective (a : GapCell v) (f : F) {i j : Modes a f}
    (eq : modeCode a f i = modeCode a f j) : i = j := by
  cases a with
  | buffer =>
    change Bool at i j
    cases i <;> cases j <;> first | rfl | cases eq
  | landing d c s q small0 later miss =>
    change Option (ReaderKey B d c s q f) at i j
    change i.map readerCode = j.map readerCode at eq
    cases i with
    | none => cases j with
      | none => rfl
      | some => cases eq
    | some x => cases j with
      | none => cases eq
      | some y =>
        have id : readerCode x = readerCode y := Option.some.inj eq
        exact congrArg some (readerCodeInjective id)

theorem nonMaskCode (a : GapCell v) (no : f ≠ .mask) (i : Modes a f) :
    ∃ r : Option R, modeCode a f i = r.map (fun x => (x,true)) := by
  cases a with
  | buffer =>
    change Bool at i
    cases i
    · exact ⟨none,rfl⟩
    exact ⟨some 0,rfl⟩
  | landing d c s q small0 later miss =>
    change Option (ReaderKey B d c s q f) at i
    cases i with
    | none => exact ⟨none,rfl⟩
    | some key =>
      rcases key with ⟨⟨r,op⟩,_,word⟩
      change EveningC.Reuse.ReadsWord op f at word
      rcases word with rfl|⟨_,bad⟩
      · exact ⟨some r,rfl⟩
      exact (no bad).elim

noncomputable def encodeGrid (table : Grid v) (slot : CellCode) (f : F) : PickCode :=
  if h : ∃ a : GapCell v, cellCode a = slot then modeCode h.choose f (table h.choose f)
  else none

theorem gridCodeAt (table : Grid v) (a : GapCell v) (f : F) :
    encodeGrid table (cellCode a) f = modeCode a f (table a f) := by
  have yes : ∃ b : GapCell v, cellCode b = cellCode a := ⟨a,rfl⟩
  rw [encodeGrid,dite_eq_left yes]
  exact congrArg (fun b : GapCell v => modeCode b f (table b f)) (cellCodeInjective yes.choose_spec)

theorem gridCodeInjective {left right : Grid v} (eq : encodeGrid left = encodeGrid right) :
    left = right := by
  funext a f
  have hit := congrFun (congrFun eq (cellCode a)) f
  rw [gridCodeAt,gridCodeAt] at hit
  exact modeCodeInjective a f hit

theorem gridNonMask (table : Grid v) (slot : CellCode) (no : f ≠ .mask) :
    ∃ r : Option R, encodeGrid table slot f = r.map (fun x => (x,true)) := by
  unfold encodeGrid
  split
  · exact nonMaskCode _ no _
  exact ⟨none,rfl⟩

#assert_proof_axioms cellCodeInjective
#assert_proof_axioms readerCodeInjective
#assert_proof_axioms modeCodeInjective
#assert_proof_axioms nonMaskCode
#assert_proof_axioms gridCodeAt
#assert_proof_axioms gridCodeInjective
#assert_proof_axioms gridNonMask
#print axioms gridCodeInjective
#print axioms gridNonMask
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
