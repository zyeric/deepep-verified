import CommVerify.EventGraph
import CommVerify.ProofAudit

namespace CommVerify.EventGraph.Prune
variable {E A V : Type} {p : Program E A V} {e : Execution E V} {x y : E}

/-- All edges that Consistent requires directly for one reads-from function. -/
def Sync (p : Program E A V) (rf : E → E) (a b : E) : Prop :=
  rf b=a ∧ p.access b=.read ∧ p.release a ∧ p.acquire b ∧ p.scopeCompatible a b

inductive Path (p : Program E A V) (rf : E → E) : E → E → Prop
  | po {a b} : p.programOrder a b → Path p rf a b
  | sync {a b} : Sync p rf a b → Path p rf a b
  | step {a b c} : Path p rf a b → Path p rf b c → Path p rf a c

theorem forced (ok : Consistent p e) (edge : Path p e.readsFrom x y) : e.cause x y := by
  induction edge with
  | po h => exact ok.programOrderCausal h
  | sync h =>
    obtain ⟨rfl,rd,rel,acq,scope⟩ := h
    exact ok.directSyncCausal rd rel acq scope
  | step _ _ first last => exact ok.causeTrans first last

def withOrder (e : Execution E V) (r : E → E → Prop) : Execution E V :=
  { e with cause := r }

theorem weaken {r : E → E → Prop} (ok : Consistent p e)
    (sub : ∀ a b, r a b → e.cause a b)
    (tr : ∀ a b c, r a b → r b c → r a c)
    (keep : ∀ a b, p.programOrder a b ∨ Sync p e.readsFrom a b → r a b) :
    Consistent p (withOrder e r) := by
  refine ⟨ok.rfIsWrite,ok.rfSameAddress,ok.valueAgreement,
    fun {_ _} h => keep _ _ (.inl h),
    fun {_} rd rel acq sc => keep _ _ (.inr ⟨rfl,rd,rel,acq,sc⟩),
    fun {_ _ _} => tr _ _ _,fun a h => ok.causeIrrefl a (sub _ _ h),
    ok.coherenceTyped,ok.coherenceTrans,ok.coherenceIrrefl,ok.coherenceTotal,
    fun {_ _} wa wb eq h => ok.causalWritesCoherent wa wb eq (sub _ _ h),
    ok.initializationCoherent,?_⟩
  intro a b h comm
  apply ok.noCommunicationCycle (sub _ _ h)
  cases comm with
  | readsFrom rd => exact .readsFrom rd
  | fromRead rd co => exact .fromRead rd co

theorem minimum (ok : Consistent p e) : Consistent p (withOrder e (Path p e.readsFrom)) :=
  weaken ok (fun _ _ h => forced ok h) (fun _ _ _ => Path.step)
    (fun _ _ h => h.elim Path.po Path.sync)

/-- The transitive closure is exact for necessity, even allowing a change
    to coherence and read values. Only reads-from is fixed here. -/
theorem necessary (ok : Consistent p e) :
    (∀ v : Execution E V, Consistent p v → v.readsFrom=e.readsFrom → v.cause x y) ↔
    Path p e.readsFrom x y := by
  refine ⟨fun h => h _ (minimum ok) rfl,?_⟩
  intro path v hv rf
  rw [←rf] at path
  exact forced hv path

/-- Erase just the old edges into y whose source is x or a successor of x.
    All other targets keep their entire past, including all RF and CO data. -/
def incoming (e : Execution E V) (x y : E) : Execution E V :=
  withOrder e (fun a b => e.cause a b ∧ (b=y → ¬ (a=x ∨ e.cause x a)))

theorem gone (e : Execution E V) (x y : E) : ¬(incoming e x y).cause x y :=
  fun h => h.2 rfl (.inl rfl)

theorem unchanged {a b : E} (diff : b≠y) :
    (incoming e x y).cause a b ↔ e.cause a b :=
  ⟨And.left,fun h => ⟨h,fun eq => False.elim (diff eq)⟩⟩

/-- A finite, local criterion on PO predecessors and at most one sync source.
    No quantification over hidden causal paths is needed. -/
theorem exactCut (ok : Consistent p e) :
    Consistent p (incoming e x y) ↔
      ∀ a, p.programOrder a y ∨ Sync p e.readsFrom a y → ¬(a=x ∨ e.cause x a) := by
  constructor
  · intro h a step
    have hit : (incoming e x y).cause a y :=
      forced h (step.elim Path.po Path.sync)
    exact hit.2 rfl
  · intro clean
    apply weaken ok (fun _ _ h => h.1)
    · intro a b c ab bc
      refine ⟨ok.causeTrans ab.1 bc.1,?_⟩
      intro eq old
      apply bc.2 eq
      rcases old with rfl | xa
      · exact .inr ab.1
      · exact .inr (ok.causeTrans xa ab.1)
    · intro a b edge
      refine ⟨forced ok (edge.elim Path.po Path.sync),?_⟩
      intro eq
      subst b
      exact clean a edge

theorem noPath (ok : Consistent p e)
    (clean : ∀ a, p.programOrder a y ∨ Sync p e.readsFrom a y → ¬(a=x ∨ e.cause x a)) :
    ¬Path p e.readsFrom x y :=
  fun h => gone e x y (forced ((exactCut ok).mpr clean) h)

#assert_proof_axioms forced
#assert_proof_axioms weaken
#assert_proof_axioms minimum
#assert_proof_axioms necessary
#assert_proof_axioms gone
#assert_proof_axioms unchanged
#assert_proof_axioms exactCut
#assert_proof_axioms noPath
end CommVerify.EventGraph.Prune
