import AMFieldRawCut

/-! On the retimed prefix compare any independent execution with the
least reference on just that prefix. Only read sources, read values and
the selected transitive causes need to be transported. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution Program)
open CommVerify.DeepEP.Normal (F Use XWord Q)
open EveningC.SerialCut (program)
open EveningC (Read)
open EveningC.Fields (slotInput)
open _root_.W2.Stream (Event Posting Issue Ended Place take stage emit fetch byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A : Type} {P : Program E A Nat} {X Y : Execution E Nat}
    {S T : E → E → Prop} {i j : E} {n : Nat}

theorem transferRead (same : ∀ r, P.access r = .read →
      Y.readsFrom r = X.readsFrom r ∧ Y.readValue r = X.readValue r)
    (carry : ∀ a b, X.cause a b → Y.cause a b)
    (orig : Read (ordered P S) X i j n) : Read (ordered P T) Y i j n :=
  ⟨orig.read,orig.write,orig.same,carry _ _ orig.earlier,
    (same i orig.read).1.trans orig.source,(same i orig.read).2.trans orig.loaded,orig.stored⟩
end

variable {B : Launch} {v : Pair.Trace B}
section
variable {u : DLayout.SharedInput B} {p : Posting v} {P : Program (Event p) Place Nat}
    {X Y : Execution (Event p) Nat} {S T : Event p → Event p → Prop}
    {e : Ended v} {f : F} {t : Use}

theorem transferRoute (same : ∀ r, P.access r = .read →
      Y.readsFrom r = X.readsFrom r ∧ Y.readValue r = X.readValue r)
    (carry : ∀ a b, X.cause a b → Y.cause a b)
    (orig : Route u p (ordered P S) X e t f) : Route u p (ordered P T) Y e t f := by
  refine ⟨orig.operand,transferRead same carry orig.landing,transferRead same carry orig.bufferRead,
    transferRead same carry orig.slotRead,fun w eq => transferRead same carry (orig.tileRead w eq),
    transferRead same carry orig.snapshot,carry _ _ orig.copied,carry _ _ orig.posted,
    fun w eq => carry _ _ (orig.staged w eq),fun w eq => carry _ _ (orig.used w eq),
    carry _ _ orig.selected,orig.copyValue.trans (same _ orig.landing.read).2.symm,
    orig.sentValue.trans (same _ orig.bufferRead.read).2.symm,?_,carry _ _ orig.ordered⟩
  intro w eq
  have who : t = .x w := by
    rcases orig.operand with plain | ⟨a,hit,same0⟩
    · rw [eq] at plain
      exact False.elim plain
    exact same0.trans (congrArg Use.x (F.x.inj (hit.symm.trans eq)))
  have rd : P.access (take p e (.x w)) = .read := by
    rw [← who]
    exact orig.slotRead.read
  exact (orig.savedValue w eq).trans (same _ rd).2.symm

theorem transferResult (same : ∀ r, P.access r = .read →
      Y.readsFrom r = X.readsFrom r ∧ Y.readValue r = X.readValue r)
    (carry : ∀ a b, X.cause a b → Y.cause a b)
    (orig : Result u p (ordered P S) X e f) : Result u p (ordered P T) Y e f := by
  have compute (s : Use → Nat) (y : XWord → Nat)
      (slot : ∀ t, slotInput f t → s t = Y.readValue (take p e t))
      (tile : ∀ w, f = .x w → y w = Y.readValue (stage p e w)) :
      P.writeValue (emit p e f) = Q.compute ((u.bytes e.issue.d).input e.issue.r) s y f := by
    apply orig.locality
    · exact fun t hit => (slot t hit).trans (same _ (orig.route t (.inl hit)).slotRead.read).2
    intro w eq
    have path := orig.route (.x w) (.inr ⟨w,eq,rfl⟩)
    exact (tile w eq).trans (same _ (path.tileRead w eq).read).2
  exact ⟨transferRead same carry orig.snapshot,fun t hit => transferRoute same carry (orig.route t hit),
    compute _ _ (fun _ _ => rfl) (fun _ _ => rfl),compute⟩
end

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (tick : Issue v → Nat)
    {R : Event p → Event p → Prop} {Y : Execution (Event p) Nat} {k : Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "alt" => raw u.bytes cold p tick
local notation "window0" => byCut alt k
local notation "rel" => ordered (program sch) R

theorem rawFinite (h : ByRead p tick) (g : CutBuilds u cold p tick R k)
    (ok : Consistent (maskP rel window0) Y) :
    FixedReads (maskP rel window0) alt Y ∧ Exact (v := v) u k (Cell Y k) ∧
    ∀ e : Ended v, e.last < k → ∀ f, Result u p (maskP rel window0) Y e f := by
  let S := steps u cold p
  let X := maskX (least sch S) window0
  let P := maskP (program sch) window0
  have old := ((least_iff u cold p tick).mpr h).1 k
  have fixed := cutFixed u cold p tick h g ok
  have same : ∀ i, P.access i = .read →
      Y.readsFrom i = X.readsFrom i ∧ Y.readValue i = X.readValue i :=
    fun i rd => ⟨(fixed i rd).source.trans (old.reads i rd).source.symm,
      (fixed i rd).loaded.trans (old.reads i rd).loaded.symm⟩
  have carry : ∀ i j, X.cause i j → Y.cause i j :=
    fun _ _ edge => cutCarry u cold p tick h g ok edge.2.2 edge.2.1
  refine ⟨fixed,?_,?_⟩
  · have eq : Cell Y k = Cell X k := by
      apply cellEq
      intro e f done
      have top : window0 (fetch p e f) := (outputLive u cold p e done f).2
      have rd : P.access (fetch p e f) = .read := _root_.W2.Mask.rd.mpr ⟨top,rfl⟩
      exact (same _ rd).2
    rw [eq]
    exact old.outputs
  intro e done f
  exact transferResult (P := P) (X := X) (Y := Y)
    (S := restricted S window0) (T := restricted R window0) same carry (old.data e done f)

#assert_proof_axioms transferRead
#assert_proof_axioms transferRoute
#assert_proof_axioms transferResult
#assert_proof_axioms rawFinite
#print axioms rawFinite
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
