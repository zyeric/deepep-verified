import EVByteMask

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open _root_.W2.Mask
variable {E A V : Type} {P : Program E A V} {X : Execution E V}
    {quiet s t : E → Prop} {N : E → Nat} {a b : E}

/-- Add only active byte predecessors at the same address. This is
    independent of RF and of the causal relation being reconstructed. -/
def horizon (P : Program E A V) (quiet : E → Prop) (N : E → Nat) (s : E → Prop) (a : E) :=
  s a ∨ ∃ b, Local P quiet N a b ∧ s b

theorem stable (out : ¬quiet a) : horizon P quiet N s a ↔ s a :=
  ⟨fun e => e.elim id (fun ⟨_,hit,_⟩ => False.elim (out hit.left)),.inl⟩

theorem growsAt (incl : ∀ a, s a → t a) :
    ∀ a, horizon P quiet N s a → horizon P quiet N t a := by
  rintro i (live|⟨j,hit,oldJ⟩)
  · exact .inl (incl i live)
  exact .inr ⟨j,hit,incl j oldJ⟩

theorem pastHorizon (d : Data P X quiet N) (past : Past X s) :
    Past (extend P X quiet N) (horizon P quiet N s) := by
  have base : Past X (horizon P quiet N s) := by
    rintro i j edge (oldJ|⟨k,jk,_⟩)
    · exact .inl (past i j edge oldJ)
    exact False.elim (d.silent i j edge jk.left)
  apply (extensionPast base).mpr
  rintro i j hit (oldJ|⟨k,jk,oldK⟩)
  · exact .inr ⟨j,hit,oldJ⟩
  exact .inr ⟨k,hit.trans jk,oldK⟩

theorem smallest (inc : ∀ a, s a → t a) (past : Past (extend P X quiet N) t) :
    ∀ a, horizon P quiet N s a → t a := by
  rintro i (oldI|⟨j,hit,oldJ⟩)
  · exact inc i oldI
  exact past i j (.inl hit) (inc j oldJ)

theorem sameHorizon (d : Data P X quiet N) (past : Past X s) :
    Past (extend P X quiet N) s ↔ horizon P quiet N s = s := by
  constructor
  · exact fun h => funext (fun i => propext ⟨smallest (fun _ x => x) h i,.inl⟩)
  intro same
  have ok := pastHorizon d past
  rw [same] at ok
  exact ok

theorem backedAt (d : Data P X quiet N) (ok : Backed P X s) :
    Backed P X (horizon P quiet N s) := by
  rintro r (oldR|⟨b,hit,oldB⟩) rd0
  · exact .inl (ok r oldR rd0)
  have source : Local P quiet N (X.readsFrom r) r :=
    commLocal d hit.left (.readsFrom rd0)
  exact .inr ⟨b,source.trans hit,oldB⟩

theorem prefixValid (d : Data P X quiet N) (ok : Consistent (program P s) (execution X s)) :
    Consistent (program P (horizon P quiet N s))
      (execution (extend P X quiet N) (horizon P quiet N s)) :=
  (exactRestriction (consistent d)).mpr (backedAt (X:=X) d ((exactRestriction d.ok).mp ok))

#assert_proof_axioms stable
#assert_proof_axioms growsAt
#assert_proof_axioms pastHorizon
#assert_proof_axioms smallest
#assert_proof_axioms sameHorizon
#assert_proof_axioms backedAt
#assert_proof_axioms prefixValid
#print axioms prefixValid
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
