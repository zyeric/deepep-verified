import AMJoinPairs
import AMFieldRawCut

/-! The union keeps the entire supplied device cut. An extra read
enters at its inspection, independently of all posting clocks.
A consistent restriction only needs the actual RF predecessor. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def Live (z : Supplied u fit h done) (p : Posting v) (k : Nat) : Carrier z p → Prop
  | .inl e => W2.Full.prefixAt z k e
  | .inr x => byCut (raw u.bytes h.cold p Issue.start) k x.val

def Seen (z : Supplied u fit h done) (p : Posting v) (k : Nat) (i : Event p) :=
  ∃ a, Match z p i a ∧ Live z p k a

theorem checked (t : Issue v → Nat) (x : Checks p) (k : Nat) :
    Live z p k (.inr x) ↔ byCut (raw u.bytes h.cold p t) k x.val := by
  obtain ⟨x,d,c,s,r,j,i,act,eq⟩ := x
  subst x
  exact (checkTime (p := p) u h.cold Issue.start act k).trans
    (checkTime (p := p) u h.cold t act k).symm

theorem seen_iff (fixed0 : OnGraph z) (hit : Match z p i a) :
    Seen z p k i ↔ Live z p k a := by
  refine ⟨?_,fun live => ⟨a,hit,live⟩⟩
  rintro ⟨b,other,live⟩
  rwa [← (identity fixed0 other hit).mp rfl]

theorem grows (fixed0 : OnGraph z) (le : k ≤ l) (a : Carrier z p) :
    Live z p k a → Live z p l a := by
  cases a with
  | inl e => exact fixed0.base.endpoint.data.timing.family.grows k l le e
  | inr x =>
    rintro ⟨on0,lt⟩
    exact ⟨on0,Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left 2 le)⟩

theorem backs (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (k : Nat) : Backed G Z (Live z p k) := by
  rintro (e|i) live read
  · exact (exactRestriction z.source.g.ok).mp
      (fixed0.base.endpoint.data.timing.family.check k) e live read
  exact (checkStore fixed0 binds run i).choose_spec.choose_spec.2.2.2 Issue.start k live

theorem cuts (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (agree : Realizes z p z.source.g.x.cause X) (k : Nat) :
    Consistent (maskP G (Live z p k)) (maskX Z (Live z p k)) :=
  (exactRestriction (together fixed0 binds run agree)).mpr (backs fixed0 binds run k)

theorem nested (fixed0 : OnGraph z) (R : Event p → Event p → Prop)
    (X : Execution (Event p) Nat) (F : Checks p → z.source.g.E) (le : k ≤ l) :
    let P := added z p R F
    let Y := combined z p X F
    let A := Live z p k
    let B := Live z p l
    maskP (maskP P B) A = maskP P A ∧ maskX (maskX Y B) A = maskX Y A :=
  _root_.W2.Mask.nested _ _ (grows fixed0 le)

#assert_proof_axioms checked
#assert_proof_axioms seen_iff
#assert_proof_axioms grows
#assert_proof_axioms backs
#assert_proof_axioms cuts
#assert_proof_axioms nested
#print axioms nested
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
