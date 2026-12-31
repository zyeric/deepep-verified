import LWRise

/-! Event- and address-preserving refinements for logical graphs.
Direction throughout is from fewer causes to more causes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.Retag
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open DHost.Append (Node)
open W2PO.Sparse Reference
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000

section Bases
variable {E A : Type} {P Q : Program E A Nat} {X Y : Execution E Nat}

/-- Same carrier. Reflect causes only on equal locations. -/
structure Thin (P Q : Program E A Nat) (X Y : Execution E Nat) : Prop where
  program : P = Q
  rf : X.readsFrom = Y.readsFrom
  values : X.readValue = Y.readValue
  co : X.coherence = Y.coherence
  sub : ∀ i j, X.cause i j → Y.cause i j
  reflect : ∀ i j, P.address i = P.address j → Y.cause i j → X.cause i j

theorem Thin.append (a : Thin P Q X Y)
    {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
    {m m' : Direct.Map v d n E A} (eq : m = m') :
    Thin (DHost.Append.program P m) (DHost.Append.program Q m')
      (DHost.Append.execution P X m) (DHost.Append.execution Q Y m') := by
  subst m'
  have same := a.program
  subst Q
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · funext i
    cases i with
    | keep e => exact congrArg Node.keep (congrFun a.rf e)
    | _ => rfl
  · funext i
    cases i with
    | keep e => exact congrFun a.values e
    | _ => rfl
  · funext i j
    cases i <;> cases j <;> first | rfl | exact congrFun (congrFun a.co _) _
  · intro i j step
    cases i <;> cases j <;> first | exact step | exact a.sub _ _ step
  intro i j loc step
  cases i <;> cases j <;> first | exact step | exact a.reflect _ _ (Option.some.inj loc) step

theorem assembled {p : D → Safe.Plan} {t : Parts p} (norm : Parts.Normalized t) :
    Thin (sparse norm).graph.p (Parts.graph t).p (sparse norm).x (Parts.graph t).x := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i j step
    rcases (sparse norm).upper step with (lt|same)|lt
    · exact False.elim (Nat.lt_irrefl 0 lt)
    · exact .inr same
    exact .inl lt
  intro i j loc edge
  have same : i.1 = j.1 := congrArg (fun a : Union.A (Parts.family t) => a.1) loc
  rcases edge with lt|e
  · change Reference.level i.1 < Reference.level j.1 at lt
    rw [same] at lt
    exact False.elim (Nat.lt_irrefl _ lt)
  exact .keep (.inr e)

/- Restore the old tag at both indexes of a dependent sum.
The tag and its payload are both unchanged. -/
variable (a : Graph) (x : Consistent P X) (y : Consistent Q Y)
local notation "l0" => Graph.mk E A P X x
local notation "r0" => Graph.mk E A Q Y y

def event : (Collate.graph l0 a).E → (Collate.graph r0 a).E
  | ⟨false,i⟩ => ⟨false,i⟩
  | ⟨true,i⟩ => ⟨true,i⟩

def addr : (Collate.graph l0 a).A → (Collate.graph r0 a).A
  | ⟨false,i⟩ => ⟨false,i⟩
  | ⟨true,i⟩ => ⟨true,i⟩

theorem inverse (i : (Collate.graph l0 a).E) : event a y x (event a x y i) = i := by
  rcases i with ⟨b,i⟩
  cases b <;> rfl

theorem addrInverse (i : (Collate.graph l0 a).A) : addr a y x (addr a x y i) = i := by
  rcases i with ⟨b,i⟩
  cases b <;> rfl

theorem samePair (R : ∀ i, (Collate.pair l0 a i).E → (Collate.pair l0 a i).E → Prop)
    (S : ∀ i, (Collate.pair r0 a i).E → (Collate.pair r0 a i).E → Prop)
    (left : ∀ i j, R false i j ↔ S false i j) (right : ∀ i j, R true i j ↔ S true i j)
    (i j : (Collate.graph l0 a).E) :
    Union.Same (Collate.pair l0 a) R i j ↔
    Union.Same (Collate.pair r0 a) S (event a x y i) (event a x y j) := by
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  cases b <;> cases c
  · exact (Union.same (Collate.pair l0 a) (rel := R) (i := false) (x := i) (y := j)).trans
      ((left i j).trans (Union.same (Collate.pair r0 a) (rel := S) (i := false) (x := i) (y := j)).symm)
  · constructor
    · intro h; cases h
    change Union.Same (Collate.pair r0 a) S ⟨false,i⟩ ⟨true,j⟩ → _
    intro h; cases h
  · constructor
    · intro h; cases h
    change Union.Same (Collate.pair r0 a) S ⟨true,i⟩ ⟨false,j⟩ → _
    intro h; cases h
  exact (Union.same (Collate.pair l0 a) (rel := R) (i := true) (x := i) (y := j)).trans
      ((right i j).trans (Union.same (Collate.pair r0 a) (rel := S) (i := true) (x := i) (y := j)).symm)

structure Static (g k : Graph) (f : g.E → k.E) (l : g.A → k.A) : Prop where
  access : ∀ i, g.p.access i = k.p.access (f i)
  location : ∀ i, l (g.p.address i) = k.p.address (f i)
  stores : ∀ i, g.p.writeValue i = k.p.writeValue (f i)
  initial : ∀ i, g.p.initializes i ↔ k.p.initializes (f i)
  release : ∀ i, g.p.release i ↔ k.p.release (f i)
  acquire : ∀ i, g.p.acquire i ↔ k.p.acquire (f i)
  scope : ∀ i j, g.p.scopeCompatible i j ↔ k.p.scopeCompatible (f i) (f j)
  po : ∀ i j, g.p.programOrder i j ↔ k.p.programOrder (f i) (f j)
  source : ∀ i, f (g.x.readsFrom i) = k.x.readsFrom (f i)
  load : ∀ i, g.x.readValue i = k.x.readValue (f i)
  coherence : ∀ i j, g.x.coherence i j ↔ k.x.coherence (f i) (f j)
  subset : ∀ i j, g.x.cause i j → k.x.cause (f i) (f j)
  localBack : ∀ i j, g.p.address i = g.p.address j →
    k.x.cause (f i) (f j) → g.x.cause i j

theorem pair (s : Thin P Q X Y) : Static (Collate.graph l0 a) (Collate.graph r0 a)
    (event a x y) (addr a x y) := by
  have eq := s.program
  subst Q
  constructor
  · rintro ⟨b,i⟩; cases b <;> rfl
  · rintro ⟨b,i⟩; cases b <;> rfl
  · rintro ⟨b,i⟩; cases b <;> rfl
  · rintro ⟨b,i⟩; cases b <;> exact Iff.rfl
  · rintro ⟨b,i⟩; cases b <;> exact Iff.rfl
  · rintro ⟨b,i⟩; cases b <;> exact Iff.rfl
  · exact samePair a x y
      (fun i => (Collate.pair (Graph.mk E A P X x) a i).p.scopeCompatible)
      (fun i => (Collate.pair (Graph.mk E A P Y y) a i).p.scopeCompatible) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  · exact samePair a x y
      (fun i => (Collate.pair (Graph.mk E A P X x) a i).p.programOrder)
      (fun i => (Collate.pair (Graph.mk E A P Y y) a i).p.programOrder) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  · rintro ⟨b,i⟩
    cases b
    · exact congrArg (Collate.device (Graph.mk E A P Y y) a) (congrFun s.rf i)
    rfl
  · rintro ⟨b,i⟩
    cases b
    · exact congrFun s.values i
    rfl
  · exact samePair a x y
      (fun i => (Collate.pair (Graph.mk E A P X x) a i).x.coherence)
      (fun i => (Collate.pair (Graph.mk E A P Y y) a i).x.coherence) (fun i j => Iff.of_eq (congrFun (congrFun s.co i) j))
      (fun _ _ => Iff.rfl)
  · rintro i j (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both b i j e =>
      cases b
      · exact .inr (.both (s.sub _ _ e))
      exact .inr (.both e)
  rintro ⟨b,i⟩ ⟨c,j⟩ loc edge
  have same : b = c := congrArg Sigma.fst loc
  subst c
  cases b
  · have eq : P.address i = P.address j := eq_of_heq (Sigma.mk.inj loc).2
    exact .inr (.both (s.reflect _ _ eq
      ((Union.cause (Collate.pair (Graph.mk E A P Y y) a) Collate.tier
        (i := false) (a := i) (b := j)).mp edge)))
  exact .inr (.both ((Union.cause (Collate.pair (Graph.mk E A P Y y) a) Collate.tier
    (i := true) (a := i) (b := j)).mp edge))
end Bases
#assert_proof_axioms Thin.append
#assert_proof_axioms assembled
#assert_proof_axioms inverse
#assert_proof_axioms addrInverse
#assert_proof_axioms samePair
#assert_proof_axioms pair
#print axioms pair
end Q1.Progress.Output.Dispatch.Late.Night.Retag
