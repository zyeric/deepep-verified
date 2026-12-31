import EVByteTighten
import W2Mask

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open _root_.W2.Mask
variable {E A V : Type} {P : Program E A V} {X : Execution E V}
    {quiet s : E → Prop} {N : E → Nat} {a b : E}

theorem masked (d : Data P X quiet N)
    (ok : Consistent (program P s) (execution X s)) :
    Data (program P s) (execution X s) quiet N := by
  refine ⟨ok,d.closed,fun x y edge => d.silent x y edge.2.2,?_,
    fun r q rd0 => d.rf r q (rd.mp rd0).2⟩
  intro i j q
  constructor
  · rintro ⟨left,right,co⟩
    obtain ⟨wi,wj,same,lt⟩ := (d.co i j q).mp co
    exact ⟨wr.mpr ⟨left,wi⟩,wr.mpr ⟨right,wj⟩,same,lt⟩
  rintro ⟨wi,wj,same,lt⟩
  obtain ⟨left,wa⟩ := wr.mp wi
  obtain ⟨right,wb⟩ := wr.mp wj
  exact ⟨left,right,(d.co i j q).mpr ⟨wa,wb,same,lt⟩⟩

theorem activeKind :
    (program P s).access a ≠ .other ↔ s a ∧ P.access a ≠ .other := by
  by_cases live : s a <;> simp [program,live]

theorem localAt :
    Local (program P s) quiet N a b ↔ s a ∧ s b ∧ Local P quiet N a b := by
  constructor
  · intro hit
    obtain ⟨xa,fa⟩ := activeKind.mp hit.first
    obtain ⟨xb,fb⟩ := activeKind.mp hit.last
    refine ⟨xa,xb,hit.left,hit.right,hit.addr,fa,fb,?_⟩
    rcases hit.order with lt|⟨eq,w,r⟩
    · exact .inl lt
    exact .inr ⟨eq,(wr.mp w).2,(rd.mp r).2⟩
  rintro ⟨xa,xb,hit⟩
  refine ⟨hit.left,hit.right,hit.addr,activeKind.mpr ⟨xa,hit.first⟩,
    activeKind.mpr ⟨xb,hit.last⟩,?_⟩
  rcases hit.order with lt|⟨eq,w,r⟩
  · exact .inl lt
  exact .inr ⟨eq,wr.mpr ⟨xa,w⟩,rd.mpr ⟨xb,r⟩⟩

/-- One globally chosen extension and no per-cut choices. Only the
    original cut needs to be closed under its original causal past. -/
theorem cutCause (past : Past X s) :
    (execution (extend P X quiet N) s).cause a b ↔
    (extend (program P s) (execution X s) quiet N).cause a b := by
  constructor
  · rintro ⟨xa,xb,hit|edge|⟨m,first,tail⟩⟩
    · exact .inl (localAt.mpr ⟨xa,xb,hit⟩)
    · exact .inr (.inl ⟨xa,xb,edge⟩)
    have xm := past m b tail xb
    exact .inr (.inr ⟨m,localAt.mpr ⟨xa,xm,first⟩,xm,xb,tail⟩)
  rintro (head|⟨xa,xb,edge⟩|⟨m,first,xm,xb,tail⟩)
  · obtain ⟨xa,xb,hit⟩ := localAt.mp head
    exact ⟨xa,xb,.inl hit⟩
  · exact ⟨xa,xb,.inr (.inl edge)⟩
  obtain ⟨xa,_,hit⟩ := localAt.mp first
  exact ⟨xa,xb,.inr (.inr ⟨m,hit,tail⟩)⟩

theorem extensionPast (past : Past X s) :
    Past (extend P X quiet N) s ↔ ∀ a b, Local P quiet N a b → s b → s a := by
  constructor
  · exact fun ok a b hit => ok a b (.inl hit)
  rintro localOrder a b (hit|edge|⟨m,first,tail⟩) live
  · exact localOrder a b hit live
  · exact past a b edge live
  exact localOrder a m first (past m b tail live)

theorem oneCut (d : Data P X quiet N)
    (ok : Consistent (program P s) (execution X s)) :
    Consistent (program P s) (execution (extend P X quiet N) s) :=
  (exactRestriction (consistent d)).mpr ((exactRestriction d.ok).mp ok)

#assert_proof_axioms masked
#assert_proof_axioms activeKind
#assert_proof_axioms localAt
#assert_proof_axioms cutCause
#assert_proof_axioms extensionPast
#assert_proof_axioms oneCut
#print axioms cutCause
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
