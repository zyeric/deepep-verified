import EVByteLaw

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 250000
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "visible0" => Definite.Joined model0 p (Exposed u fit h done)
local notation "live0" => Live model0 p
local notation "actor0" => Carrier model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "quiet0" => dormant u fit h done p
local notation "serial0" => serial u fit h done p

/-- The enlarged mask never moves the occurrence of any matched
    operation. It may expose additional native ingress bytes. -/
theorem sameLogical {i : Event p} {a : actor0} (hit : Match model0 p i a)
    (H : Checks p → (model0).source.g.E) (k : Nat) :
    (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) a ↔ live0 k a :=
  ByteTighten.stable (fun quiet => quiet (matchVisible u fit h done hit))

theorem larger {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (k : Nat) :
    _root_.W2.Mask.Past (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) ∧
    Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k))) (cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k))) ∧
    (∀ a, live0 k a → (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) a) ∧
    (∀ a, visible0 a → ((ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) a ↔ live0 k a)) ∧
    (∀ s, (∀ a, live0 k a → s a) → _root_.W2.Mask.Past (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) s → ∀ a, (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) a → s a) ∧
    (_root_.W2.Mask.Past (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k) ↔ (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) = live0 k) := by
  have d := actual u fit h done fixed0 g
  exact ⟨ByteTighten.pastHorizon d (g.past k),
    ByteTighten.prefixValid d (g.actual.restriction k),
    fun _ => .inl,fun _ visible => ByteTighten.stable (fun quiet => quiet visible),
    fun _ inc old => ByteTighten.smallest inc old,ByteTighten.sameHorizon d (g.past k)⟩

theorem grow (fixed0 : OnGraph model0) (p : Posting v)
    (H : Checks p → (model0).source.g.E) {k l : Nat} (le : k ≤ l) :
    ∀ a, (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) (dormant u fit h done p) (serial u fit h done p) ((Live model0 p) k)) a → ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) (dormant u fit h done p) (serial u fit h done p) ((Live model0 p) l) a :=
  ByteTighten.growsAt (Join.grows fixed0 le)

theorem completeAt {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) (k : Nat) (le : n ≤ k) :
    (ByteTighten.horizon (added model0 p (Join.guarded u h.cold p n) H) quiet0 serial0 (live0 k)) = live0 k := by
  funext a
  exact propext ⟨fun _ => (g.full k).mpr le a,.inl⟩

#assert_proof_axioms sameLogical
#assert_proof_axioms larger
#assert_proof_axioms grow
#assert_proof_axioms completeAt
#print axioms larger
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
