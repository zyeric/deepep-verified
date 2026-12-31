import AMRenameData
import AMJoinLive

/-! Only metadata inspections occupy the additional summand. Their
correspondence needs no sent predicate equality. On a finished trace
it transports a bound writer, and the entire observed domain. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
open _root_.W2.Stream (Posting Event Issue)
open Q1.Progress.Evening (Provider)
open Entrance Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p q : Posting v} {i : Event p} {j : Event q}

theorem checkUnique (q : Posting v) (x : Join.Checks p) :
    ∃ y : Join.Checks q, Rel p q x.val y.val ∧
      ∀ w : Join.Checks q, Rel p q x.val w.val → w = y := by
  obtain ⟨i,d,c,s,r,b,k,hit,eq⟩ := x
  subst i
  let y : Join.Checks q := ⟨checkMask q d c s r b k,d,c,s,r,b,k,hit,rfl⟩
  refine ⟨y,rfl,?_⟩
  intro w a
  exact Subtype.ext (a.only rfl)

noncomputable def checkMove (q : Posting v) (x : Join.Checks p) : Join.Checks q :=
  (checkUnique q x).choose

theorem checkRel (q : Posting v) (x : Join.Checks p) :
    Rel p q x.val (checkMove q x).val := (checkUnique q x).choose_spec.1

theorem checkMove_iff {x : Join.Checks p} {y : Join.Checks q} :
    Rel p q x.val y.val ↔ y = checkMove q x := by
  constructor
  · exact (checkUnique q x).choose_spec.2 y
  rintro rfl
  exact checkRel q x

theorem checkRound (q : Posting v) (x : Join.Checks p) : checkMove p (checkMove q x) = x :=
  (checkMove_iff.mp (checkRel q x).swap).symm

theorem checkCompose (q r : Posting v) (x : Join.Checks p) :
    checkMove r (checkMove q x) = checkMove r x :=
  checkMove_iff.mp ((checkRel q x).comp (checkRel r (checkMove q x)))

variable {F : Join.Checks p → z.source.g.E} {G : Join.Checks q → z.source.g.E}

theorem checkBound (binds : Join.Bound z p F) (q : Posting v) :
    Join.Bound z q (fun y => F (checkMove p y)) :=
  fun y => ((checkRel p y).swap.source u h.cold done).toImage (binds (checkMove p y))

theorem Rel.writer {x : Join.Checks p} {y : Join.Checks q} (a : Rel p q x.val y.val)
    (fixed0 : OnGraph z) (left : Join.Bound z p F) (right : Join.Bound z q G) : F x = G y :=
  ((fixed0.images q).exactPair _ _ _ _ ((a.source u h.cold done).toImage (left x)) (right y)).mp rfl

theorem checkWriter (fixed0 : OnGraph z) (left : Join.Bound z p F) (right : Join.Bound z q G)
    (x : Join.Checks p) : F x = G (checkMove q x) :=
  (checkRel q x).writer fixed0 left right

theorem Rel.seenForward (a : Rel p q i j) (z : Supplied u fit h done) (k : Nat)
    (seen : Join.Seen z p k i) : Join.Seen z q k j := by
  obtain ⟨e|x,hit,live⟩ := seen
  · exact ⟨.inl e,a.toImage hit,live⟩
  change i = x.val at hit
  subst i
  exact ⟨.inr ⟨j,a.inspection x.property⟩,rfl,(a.inside u h.cold done Issue.start k).mp live⟩

theorem Rel.seen (a : Rel p q i j) (z : Supplied u fit h done) (k : Nat) :
    Join.Seen z p k i ↔ Join.Seen z q k j :=
  ⟨a.seenForward z k,a.swap.seenForward z k⟩

#assert_proof_axioms checkUnique
#assert_proof_axioms checkRel
#assert_proof_axioms checkMove_iff
#assert_proof_axioms checkRound
#assert_proof_axioms checkCompose
#assert_proof_axioms checkBound
#assert_proof_axioms Rel.writer
#assert_proof_axioms checkWriter
#assert_proof_axioms Rel.seen
#print axioms checkWriter
#print axioms Rel.seen
end Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
