import AMJoinInspect

/-! Only the field order and the inspection-to-load decisions
are requested in program order. A witness then adds mapped causes
in its execution. All three relations are explicit. -/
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

local notation "model0" => W2.Rise.model u fit h done
local notation "base" => steps u h.cold p

def guarded (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (n : Nat) (i j : Event p) :=
  steps u cold p i j ∨ Decision p n i j

def closure (z : Supplied u fit h done) (p : Posting v) (i j : Event p) :=
  guarded u h.cold p n i j ∨ Sends p z.source i j

noncomputable def witness (z : Supplied u fit h done) (p : Posting v) :=
  least (_root_.W2.Stream.trace u.bytes h.cold p) (closure z p)

local notation "strict0" => guarded u h.cold p n
local notation "extra" => closure model0 p
local notation "chosen" => witness model0 p

theorem buildsGuarded : Builds u h.cold p strict0 :=
  fun _ _ e => .edge (.inl e)

theorem buildsClosure (z : Supplied u fit h done) (p : Posting v) :
    Builds u h.cold p (closure z p) := fun _ _ e => .edge (.inl (.inl e))

theorem rooted (main : Endpoint model0) (p : Posting v) : Rooted model0 p (closure model0 p) := by
  rintro a b ((e|e)|e)
  · exact .inl e
  · exact .inr (strictDecision main e)
  exact .inr (sentStrict (onGraph main) e)

theorem witnessRun (main : Endpoint model0) (p : Posting v) :
    Running model0 p (guarded u h.cold p n) (witness model0 p) :=
  rootedRun (onGraph main) (rooted main p) (buildsClosure _ p) (buildsGuarded (h := h)) (fun _ _ => Or.inl)

theorem ordinary (main : Endpoint model0) (p : Posting v) :
    Running model0 p (steps u h.cold p) (witness model0 p) :=
  rootedRun (onGraph main) (rooted main p) (buildsClosure _ p) (FieldOrder.self u h.cold p)
    (fun _ _ e => .inl (.inl e))

theorem reflects (main : Endpoint model0) (p : Posting v) :
    Realizes model0 p (model0).source.g.x.cause (witness model0 p) :=
  fun _ _ _ _ a b => ⟨directed (onGraph main) (rooted main p) a b,
    fun edge => Chain.edge (.inr ⟨_,_,a,b,edge⟩)⟩

theorem witnessClosed (main : Endpoint model0) (p : Posting v) :
    Closed model0 p (witness model0 p) := by
  obtain ⟨f,binds,_⟩ := bind (onGraph main) p
  intro k i j on0 path
  clear on0
  change Chain (closure model0 p) i j at path
  induction path with
  | edge e =>
    rcases e with (a|b)|c
    · exact step (onGraph main) binds (ordinary main p) a
    · exact beforeDecision (onGraph main) b
    exact sent (onGraph main) c
  | join _ _ left right => exact fun live => left (right live)

#assert_proof_axioms buildsGuarded
#assert_proof_axioms buildsClosure
#assert_proof_axioms rooted
#assert_proof_axioms witnessRun
#assert_proof_axioms ordinary
#assert_proof_axioms reflects
#assert_proof_axioms witnessClosed
#print axioms witnessClosed
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
