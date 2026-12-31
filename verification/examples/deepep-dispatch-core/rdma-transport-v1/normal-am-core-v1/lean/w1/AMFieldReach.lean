import AMFieldRun

/-! Necessity for universal cause, with generation and field reuse
allowed. A local conflict never changes the stored field. The only
cross-field step is the matching index feeding a weight. Replicas
within one field are distinguished by the direct-edge lemma. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.DeepEP.Normal (Use F XWord)
open EveningC.Fields (slotInput operand needs)
open _root_.W2.Stream (Event Posting Ended Place pack load fill pull deposit take store stage
  emit fetch)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def label : Place → F
  | .inl (_, .rdma _ _ _ f) => f
  | .inl (_, .nvl _ _ _ f) => f
  | .inl (_, .tile _ _ w) => .x w
  | .inl (_, .output _ _ f) => f
  | .inr (.inl (_,f)) => f
  | .inr (.inr (.inl (_,_,f))) => f
  | .inr (.inr (.inr (.inl (_,w)))) => .x w
  | .inr (.inr (.inr (.inr (_,f)))) => f

theorem trans {f g h : F} (first : needs g h) (last : needs f g) : needs f h := by
  rcases first with same|⟨k,eq,idx⟩
  · rw [same]
    exact last
  rcases last with same | ⟨l,_,other⟩
  · exact .inr ⟨k,same.symm.trans eq,idx⟩
  cases eq.symm.trans other

theorem onlyX {f : F} {w : XWord} (need : needs f (.x w)) : f = .x w := by
  rcases need with eq | ⟨k,_,contra⟩
  · exact eq.symm
  cases contra

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) {i j : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem stepNeeds (edge : steps u cold p i j) :
    needs (label ((sch).addr j)) (label ((sch).addr i)) := by
  rcases edge with loc | d
  · exact .inl (congrArg label loc.1.2.1)
  cases d with
  | scalar _ _ _ hit => exact EveningC.Fields.slotNeeds hit
  | _ => exact .inl rfl

theorem pathNeeds (path : Chain (steps u cold p) i j) :
    needs (label ((sch).addr j)) (label ((sch).addr i)) := by
  induction path with
  | edge h => exact stepNeeds u cold p h
  | join _ _ left right => exact trans left right

theorem scalarOnly (edge : Edge p i j) (e : Ended v) (t : Use) (f : F)
    (left : i = take p e t) (right : j = emit p e f) : slotInput f t := by
  cases edge with
  | scalar q a g hit =>
    have slots := (Deps.taken_eq p left).2
    have pair : (q,g) = (e,f) :=
      Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj right))))
    have out := (Prod.mk.inj pair).2
    rw [← out,← slots]
    exact hit
  | save => cases right
  | _ => cases left

theorem takeOnly (e : Ended v) (f : F) (t : Use)
    (path : Chain (steps u cold p) (take p e t) (emit p e f)) : operand f t := by
  by_cases fast : ∃ w, t = .x w
  · obtain ⟨w,rfl⟩ := fast
    have need : needs f (.x w) := pathNeeds u cold p path
    exact .inr ⟨w,onlyX need,rfl⟩
  have plain : Deps.NonX t := fun w eq => fast ⟨w,eq⟩
  have key := Deps.essential_operand u cold p e t f plain
  have direct := Deps.essential_direct u cold p key _ (inFlow u cold p) path
  rcases direct with loc | d
  · exact ((depActive u cold p (.operand e t f)).2.2 loc.1.2.1).elim
  exact .inl (scalarOnly p d e t f rfl rfl)

theorem reachPack (e : Ended v) (f g : F) :
    Chain (steps u cold p) (pack p e.issue g) (fetch p e f) ↔ needs f g := by
  constructor
  · exact fun h => pathNeeds u cold p h
  intro need
  have r := (canonical u cold p).2.1 (e.last+1) e (Nat.lt_succ_self _) f
  exact (r.ordered g need).2.2

theorem reachStage (e : Ended v) (f : F) (w : XWord) :
    Chain (steps u cold p) (stage p e w) (emit p e f) ↔ f = .x w := by
  constructor
  · exact fun h => onlyX (w := w) (f := f) (pathNeeds u cold p h)
  rintro rfl
  exact .edge (.inr (.arg e w))

theorem reachTake (e : Ended v) (f : F) (t : Use) :
    Chain (steps u cold p) (take p e t) (emit p e f) ↔ operand f t := by
  refine ⟨takeOnly u cold p e f t,?_⟩
  intro dep
  have r := (canonical u cold p).2.1 (e.last+1) e (Nat.lt_succ_self _) f
  exact (r.route t dep).selected.2.2

theorem reachPull (e : Ended v) (f g : F) :
    Chain (steps u cold p) (pull p e.issue g) (emit p e f) ↔ needs f g := by
  constructor
  · exact fun h => pathNeeds u cold p h
  intro need
  obtain ⟨t,hit,rfl⟩ := (support f g).mp need
  have r := (canonical u cold p).2.1 (e.last+1) e (Nat.lt_succ_self _) f
  have route := r.route t hit
  exact .join route.posted.2.2 (.join route.slotRead.earlier.2.2 route.selected.2.2)

#assert_proof_axioms trans
#assert_proof_axioms onlyX
#assert_proof_axioms stepNeeds
#assert_proof_axioms pathNeeds
#assert_proof_axioms scalarOnly
#assert_proof_axioms takeOnly
#assert_proof_axioms reachPack
#assert_proof_axioms reachStage
#assert_proof_axioms reachTake
#assert_proof_axioms reachPull
#print axioms reachTake
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
