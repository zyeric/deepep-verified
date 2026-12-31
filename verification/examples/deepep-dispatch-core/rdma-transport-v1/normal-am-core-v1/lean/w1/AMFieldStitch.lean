import AMFieldMatch

/-! Consistency of the original stitch at field order. In the retained
region only local conflicts and the selected field edges are required.
Surplus causes, including reversed nonconflicting ones, are copied. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut prefixAt)
open Cross (SamePrefix Keeps stitch appendCause)
set_option maxRecDepth 65536
set_option maxHeartbeats 15500000

variable {B : Launch} {v w : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {X : Execution (Event p) Nat}
    {same : Viability.PairedSame v w n}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes init q

theorem Fragment.valid (s : Fragment u cold n X) :
    Consistent (ordered (prefixAt u.bytes cold p n) (restricted (steps u cold p) (byCut old n))) X := s

theorem accepted (s : Fragment u cold n X)
    (paired : SamePrefix u cold init n X (stitch u cold init n q X))
    (i j : Event q) (edge : localOrder (program new) i j ∨ Edge q i j) :
    appendCause u cold init n X i j := by
  have all0 : flow u init q i j := Or.elim edge Or.inl (fun d => Or.inr (parent q d))
  by_cases live : byCut new n j
  · obtain ⟨x,a⟩ := paired.backward i (Deps.cutClosed u init q n i j all0 live)
    obtain ⟨y,b⟩ := paired.backward j live
    refine .inl ⟨x,y,a,b,?_⟩
    rcases edge with loc | d
    · apply s.cover
      unfold prefixAt
      rw [← local_mask]
      exact ⟨a.left,b.left,(a.order b).mpr loc⟩
    exact s.valid.programOrderCausal ⟨a.left,b.left,.inr ((edgeAcross paired a b).mpr d)⟩
  exact .inr ⟨live,.inr (flowSub u init q i j all0)⟩

theorem stitched (s : Fragment u cold n X) (kept : Keeps same p q)
    (init : w.state 0 = Pair.initial B) :
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes init q)) (steps u init q)) (stitch u cold init n q X) := by
  have keep := accepted s (observed s kept init)
  refine AM.extend (_root_.W2.Stream.spans u.bytes init q)
    (R := steps u init q) (T := appendCause (q := q) u cold init n X)
    (fun i j e => keep i j (Or.elim e (fun b => Or.inl b.1) Or.inr))
    (fun i j e => keep i j (.inl e)) ?_ ?_
  · intro i j k first last
    rcases first with ⟨x,y,a,b,xy⟩|⟨out,before⟩
    · rcases last with ⟨y',z,b',c,yz⟩|⟨off,_⟩
      · have eq := b.swap.only b'.swap
        subst y'
        exact .inl ⟨x,z,a,c,s.valid.causeTrans xy yz⟩
      exact .inr ⟨off,.inl a.right⟩
    rcases last with ⟨_,_,b,_,_⟩|⟨off,live|after⟩
    · exact (out b.right).elim
    · exact (out live).elim
    exact .inr ⟨off,Or.elim before Or.inl (fun h => Or.inr (EveningC.SerialCut.trans h after))⟩
  rintro i (⟨x,y,a,b,h⟩|⟨off,live|before⟩)
  · have eq := a.swap.only b.swap
    subst y
    exact s.valid.causeIrrefl x h
  · exact off live
  exact EveningC.SerialCut.irrefl _ before

#assert_proof_axioms Fragment.valid
#assert_proof_axioms accepted
#assert_proof_axioms stitched
#print axioms stitched
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
