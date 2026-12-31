import NWBoundsIff

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Backed)
open Pulse (Node Reads Writes key number clock source)

set_option maxRecDepth 16384
set_option maxHeartbeats 5600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {a b r : Node}

/-- Positive writes force exactly the same outgoing edges as the native
book within their own cell. Include all real accesses as possible targets. -/
theorem positiveNeed (h : ∀ n, Backed v n) (pos : 0 < clock a)
    (edge : (book v).cause a b) : Need v a b := by
  obtain ⟨wa,loc,next⟩ := edge
  rcases next with ⟨wb,lt⟩ | ⟨rd,le⟩
  · exact .inl ⟨wa,wb,loc,pos,lt⟩
  have ref := (streamIffWholeRF.mp (bookStream h)).1
  have read := allRead.mpr rd
  have wr : Written v (source v b) := allWrite.mp (ref.rfIsWrite read)
  have tag : key (source v b) = key b := ref.rfSameAddress read
  refine .inr ⟨rd,?_⟩
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · exact .inl (writtenEqual wa wr (loc.trans tag.symm) eq)
  exact .inr ⟨wa,wr,loc.trans tag.symm,pos,lt⟩

theorem positiveExact (s : Stream v X) (wa : Written v a) (pos : 0 < clock a)
    (addr : key a = key b) : (visible v X).cause a b ↔ (book v).cause a b :=
  ⟨(forcedCause s).allowed wa addr,fun edge =>
    (forcedCause s).required (positiveNeed s.history pos edge)⟩

theorem needDescription (h : ∀ n, Backed v n) :
    Need v a b ↔ (book v).cause a b ∧
      (0 < clock a ∨ (Observed v b ∧ a = source v b)) := by
  constructor
  · intro req
    refine ⟨((forcedCause (bookStream h)).required req).2.2,?_⟩
    rcases req with po|⟨rd,e|po⟩
    · exact .inl po.2.2.2.1
    · exact .inr ⟨rd,e⟩
    exact .inl po.2.2.2.1
  rintro ⟨edge,pos|⟨rd,eq⟩⟩
  · exact positiveNeed h pos edge
  exact .inr ⟨rd,.inl eq⟩

theorem needClosed (h : ∀ n, Backed v n) {c : Node}
    (ab : Need v a b) (bc : Need v b c) : Need v a c := by
  have ref := forcedCause (bookStream h)
  have mid : Written v b := ((needDescription h).mp bc).1.1
  have pos : 0 < clock a :=
    ((needDescription h).mp ab).2.resolve_right (fun q => Pulse.disjoint mid q.1)
  exact positiveNeed h pos (ref.trans (ref.required ab) (ref.required bc)).2.2

def least (v : Pair.Trace B) : Execution Node Nat := {book v with cause := Need v}

theorem leastStream (h : ∀ n, Backed v n) : Stream v (least v) := by
  have ok := bookStream h
  have bound := forcedCause ok
  apply (causeOnly (Y := least v) ok ⟨fun _ _ => ⟨rfl,rfl⟩,rfl⟩).mpr
  constructor
  · intro a b c ab bc
    exact ⟨ab.1,bc.2.1,needClosed h ab.2.2 bc.2.2⟩
  · intro a edge
    exact bound.strict a (bound.required edge.2.2)
  · intro a b req
    have live := bound.required req
    exact ⟨live.1,live.2.1,req⟩
  intro a b _ _ edge
  exact (bound.required edge.2.2).2.2

theorem leastIff : Stream v (least v) ↔ ∃ Y, Stream v Y :=
  ⟨fun s => ⟨_,s⟩,fun ⟨_,s⟩ => leastStream s.history⟩

theorem necessaryIffAll (h : ∀ n, Backed v n) :
    Need v a b ↔ ∀ Y, Stream v Y → (visible v Y).cause a b :=
  ⟨fun req _ s => (forcedCause s).required req,fun all => (all _ (leastStream h)).2.2⟩

#assert_proof_axioms positiveNeed
#assert_proof_axioms positiveExact
#assert_proof_axioms needDescription
#assert_proof_axioms needClosed
#assert_proof_axioms leastStream
#assert_proof_axioms leastIff
#assert_proof_axioms necessaryIffAll
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
