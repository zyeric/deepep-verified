import AMSuffixLeast

/-! The matched prefix is closed for predecessors of the augmented
relation. Therefore any path touching a recorded edge compresses to
one recorded edge at its beginning and an optional ordinary tail. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut)
open Cross (Match SamePrefix)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v w : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i j : Event q} {a b : Event p}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes init q
local notation "base" => steps u init q
local notation "prog" => ordered (program new) base
local notation "rel" => edges u cold init n q X
local notation "small" => minimal u cold init n q X

theorem Recorded.bounds (hit : Recorded u cold init n X i j) :
    byCut new n i ∧ byCut new n j := by
  obtain ⟨_,_,l,r,_⟩ := hit
  exact ⟨l.right,r.right⟩

theorem past (path : Chain rel i j) : byCut new n j → byCut new n i := by
  induction path with
  | edge e =>
    rcases e with step|hit
    · exact Deps.cutClosed u init q n _ _ (inFlow u init q _ _ step)
    exact fun _ => hit.bounds.1
  | join _ _ l r => exact fun top => l (r top)

theorem trimmed (data : SamePrefix u cold init n X Y) (ok : Consistent prog Y)
    (path : Chain rel i j) (top : byCut new n j) : Recorded u cold init n X i j := by
  obtain ⟨a,l⟩ := data.backward _ (past path top)
  obtain ⟨b,r⟩ := data.backward _ top
  exact ⟨a,b,l,r,(data.relations _ _ _ _ l r).2.1.mpr (below data ok path)⟩

theorem shape_iff (data : SamePrefix u cold init n X Y) (ok : Consistent prog Y) :
    Chain rel i j ↔ Chain base i j ∨ Recorded u cold init n X i j ∨
      ∃ k, Recorded u cold init n X i k ∧ Chain base k j := by
  constructor
  · intro path
    induction path with
    | edge e =>
      rcases e with step|hit
      · exact .inl (.edge step)
      exact .inr (.inl hit)
    | @join x y z first last left right =>
      rcases right with direct|hit|⟨t,hit,tail⟩
      · rcases left with straight|obs|⟨d,obs,go⟩
        · exact .inl (straight.join direct)
        · exact .inr (.inr ⟨y,obs,direct⟩)
        exact .inr (.inr ⟨d,obs,go.join direct⟩)
      · exact .inr (.inl (trimmed data ok (.join first last) hit.bounds.2))
      exact .inr (.inr ⟨t,trimmed data ok (.join first (.edge (.inr hit))) hit.bounds.2,tail⟩)
  rintro (path|hit|⟨k,hit,tail⟩)
  · exact path.enlarge (fun _ _ edge => .inl edge)
  · exact .edge (.inr hit)
  exact .join (.edge (.inr hit)) (tail.enlarge (fun _ _ edge => .inl edge))

#assert_proof_axioms Recorded.bounds
#assert_proof_axioms past
#assert_proof_axioms trimmed
#assert_proof_axioms shape_iff
#print axioms shape_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
