import AMKernel

/-! The direct X operand can always travel through its own tile.
Remove all such shortcuts at once, independently of the input, posting
policy and eventual completion. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Ended Issue load fill pull deposit take store stage emit)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def NonX (t : Use) := ∀ w, t ≠ .x w

def Shortcut (i j : Event p) :=
  ∃ (e : Ended v) (w : XWord) (f : F), i = take p e (.x w) ∧ j = emit p e f

def essential (i j : Event p) := links u cold p i j ∧ ¬ Shortcut p i j

theorem isDep {i j : Event p} (hit : Shortcut p i j) : Depends p i j := by
  obtain ⟨e,w,f,rfl,rfl⟩ := hit
  exact .operand e (.x w) f

theorem nonlocal0 {i j : Event p} (hit : localOrder (program sch) i j) :
    ¬ Shortcut p i j := fun fast => (depActive u cold p (isDep p fast)).2.2 hit.2.1

theorem basic {i j : Event p} (h : basis (program sch) i j) :
    essential u cold p i j := ⟨.inl h,nonlocal0 u cold p h.1⟩

theorem essential_input (i : Issue v) (f : F) :
    essential u cold p (load p i f) (fill p i f) := by
  refine ⟨.inr (.input i f),?_⟩
  rintro ⟨_,_,_,eq,_⟩
  cases eq

theorem essential_post (x : p.Written) (f : F) :
    essential u cold p (pull p x.val f) (deposit p x f) := by
  refine ⟨.inr (.post x f),?_⟩
  rintro ⟨_,_,_,eq,_⟩
  cases eq

theorem essential_save (e : Ended v) (w : XWord) :
    essential u cold p (take p e (.x w)) (store p e w) := by
  refine ⟨.inr (.save e w),?_⟩
  rintro ⟨_,_,_,_,eq⟩
  cases eq

theorem essential_arg (e : Ended v) (w : XWord) (f : F) :
    essential u cold p (stage p e w) (emit p e f) := by
  refine ⟨.inr (.arg e w f),?_⟩
  rintro ⟨_,_,_,eq,_⟩
  cases eq

theorem taken_eq {e g : Ended v} {t q : Use} (eq : take p e t = take p g q) :
    e = g ∧ t = q := by
  have same : (e,t) = (g,q) :=
    Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))
  exact Prod.mk.inj same

theorem essential_operand (e : Ended v) (t : Use) (f : F) (ordinary : NonX t) :
    essential u cold p (take p e t) (emit p e f) := by
  refine ⟨.inr (.operand e t f),?_⟩
  rintro ⟨_,w,_,eq,_⟩
  exact ordinary w (taken_eq p eq).2

theorem tile (e : Ended v) (w : XWord) :
    essential u cold p (store p e w) (stage p e w) := by
  apply basic u cold p
  exact (basis_source (i := store p e w) (j := stage p e w)
    (_root_.W2.Stream.spans u.bytes cold p) rfl).mpr rfl

theorem indirect (e : Ended v) (w : XWord) (f : F) :
    ¬ essential u cold p (take p e (.x w)) (emit p e f) ∧
    Chain (essential u cold p) (take p e (.x w)) (emit p e f) :=
  ⟨fun h => h.2 ⟨e,w,f,rfl,rfl⟩,
    .join (.edge (essential_save u cold p e w))
      (.join (.edge (tile u cold p e w)) (.edge (essential_arg u cold p e w f)))⟩

theorem generates : Generates u cold p (essential u cold p) := by
  intro i j h
  by_cases fast : Shortcut p i j
  · obtain ⟨e,w,f,rfl,rfl⟩ := fast
    exact (indirect u cold p e w f).2
  exact .edge ⟨h,fast⟩

theorem linksFlow : ∀ i j, links u cold p i j → flow u cold p i j := by
  rintro i j (pair|d)
  · exact .inl pair.1
  exact .inr d

theorem included : ∀ i j, essential u cold p i j → flow u cold p i j :=
  fun i j h => linksFlow u cold p i j h.1

#assert_proof_axioms isDep
#assert_proof_axioms nonlocal0
#assert_proof_axioms basic
#assert_proof_axioms essential_input
#assert_proof_axioms essential_post
#assert_proof_axioms essential_save
#assert_proof_axioms essential_arg
#assert_proof_axioms taken_eq
#assert_proof_axioms essential_operand
#assert_proof_axioms tile
#assert_proof_axioms indirect
#assert_proof_axioms generates
#assert_proof_axioms linksFlow
#assert_proof_axioms included
#print axioms generates
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
