import EVSourceWhole

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}

/-- A potential release/acquire pair with exactly one possible source.
No execution field occurs anywhere in this predicate. -/
def PrivateSignal {E A : Type} (P : Program E A Nat) (w r : E) :=
  P.access r = .read ∧ P.release w ∧ P.acquire r ∧ P.scopeCompatible w r ∧
    ∀ i, P.access i = .write → P.address i = P.address r → i = w

theorem signalForced {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {a b : E} (ok : Consistent P X) (key : PrivateSignal P a b) : X.cause a b := by
  obtain ⟨rd,rel,acq,scope,one⟩ := key
  have id0 := one _ (ok.rfIsWrite rd) (ok.rfSameAddress rd)
  exact Prune.forced ok (.sync ⟨id0,rd,rel,acq,scope⟩)

theorem signalCut {E A : Type} {P : Program E A Nat} {s : E → Prop} {a b : E}
    (key : PrivateSignal P a b) (l : s a) (r : s b) :
    PrivateSignal (_root_.W2.Mask.program P s) a b := by
  obtain ⟨rd,rel,acq,scope,one⟩ := key
  exact ⟨_root_.W2.Mask.rd.mpr ⟨r,rd⟩,⟨l,rel⟩,⟨r,acq⟩,⟨l,r,scope⟩,
    fun i w => one i (_root_.W2.Mask.wr.mp w).2⟩

structure Generated {E A : Type} (P : Program E A Nat) (R : E → E → Prop) : Prop where
  direct : ∀ a b, P.programOrder a b → R a b
  once : ∀ a b, PrivateSignal P a b → R a b
  trans : ∀ i j k, R i j → R j k → R i k

theorem restrictJoin {L D A C : Type} {P : Program L A Nat} {Q : Program D C Nat}
    {J : L → D → Prop} {N : L → Prop} {f : Subtype N → D}
    {R : Join.Side D N → Join.Side D N → Prop}
    (base : Generated (Join.program P Q J N f) R) :
    Generated Q (fun i j => R (.inl i) (.inl j)) := by
  refine ⟨fun _ _ e => base.direct _ _ (.inl e),?_,fun _ _ _ => base.trans _ _ _⟩
  intro i j key
  refine base.once _ _ ⟨key.1,key.2.1,key.2.2.1,key.2.2.2.1,?_⟩
  rintro (a|x) w same
  · exact congrArg Sum.inl (key.2.2.2.2 a w same)
  contradiction

theorem restrictDevice (g a : Graph)
    {R : (Collate.graph g a).E → (Collate.graph g a).E → Prop}
    (base : Generated (Collate.graph g a).p R) :
    Generated g.p (fun i j => R ⟨false,i⟩ ⟨false,j⟩) := by
  refine ⟨fun _ _ e => base.direct _ _ (.both e),?_,fun _ _ _ => base.trans _ _ _⟩
  intro i j key
  refine base.once _ _ ⟨key.1,key.2.1,key.2.2.1,.both key.2.2.2.1,?_⟩
  rintro ⟨b,e⟩ wr same
  have tag : b = false := congrArg Sigma.fst same
  subst b
  exact congrArg (fun i : g.E => (⟨false,i⟩ : (Collate.graph g a).E))
    (key.2.2.2.2 e wr (eq_of_heq (Sigma.mk.inj same).2))

open DHost.Append (Node)
variable {d : D} {s : Graph} {m : Direct.Map v d n s.E s.A}
    (inv : DHost.Inventory s.p s.x m)
local notation "extG" => DHost.Append.graph s inv

theorem restrictHost {R : (extG).E → (extG).E → Prop}
    (base : Generated (extG).p R) :
    Generated s.p (fun i j => R (.keep i) (.keep j)) := by
  refine ⟨fun _ _ e => base.direct _ _ e,?_,fun _ _ _ => base.trans _ _ _⟩
  intro i j key
  refine base.once _ _ ⟨key.1,key.2.1,key.2.2.1,key.2.2.2.1,?_⟩
  intro a wr same
  rcases DHost.Append.writer wr with rfl|⟨x,rfl,w⟩
  · contradiction
  exact congrArg Node.keep (key.2.2.2.2 x w (Option.some.inj same))

/-- No RF premise on a comparison relation. The two host accesses at
a private completion address force the synchronizing edge. -/
theorem hostForced {R : (extG).E → (extG).E → Prop}
    (base : Generated (extG).p R)
    (old : Explains s (fun i j => R (.keep i) (.keep j))) :
    Explains extG R := by
  have signal : R .signal .wait := by
    refine base.once _ _ ⟨rfl,True.intro,True.intro,True.intro,?_⟩
    intro a wr same
    rcases DHost.Append.writer wr with eq|⟨i,rfl,_⟩
    · exact eq
    contradiction
  have ends (a : s.E) : R (.keep a) .signal := base.direct _ _ True.intro
  have starts (r k f) : R .wait (.copy r k f) := base.direct _ _ True.intro
  intro a b hit
  cases a <;> cases b
  · exact old _ _ hit
  · exact ends _
  · exact base.trans _ _ _ (ends _) signal
  · exact base.trans _ _ _ (base.trans _ _ _ (ends _) signal) (starts _ _ _)
  · exact False.elim hit
  · exact False.elim hit
  · exact signal
  · exact base.trans _ _ _ signal (starts _ _ _)
  · exact False.elim hit
  · exact False.elim hit
  · exact False.elim hit
  · exact starts _ _ _
  all_goals exact False.elim hit

#assert_proof_axioms signalForced
#assert_proof_axioms signalCut
#assert_proof_axioms restrictJoin
#assert_proof_axioms restrictDevice
#assert_proof_axioms restrictHost
#assert_proof_axioms hostForced
#print axioms hostForced
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
