import AMJoinToggle
import AMJoinLeast
import AMForced

/-! Any non-vacuous order enforces the full Running contract
and inspection dependencies precisely by reachability. Inside the
largest allowed physical extension, no indirect inspection paths
can replace selected edges. -/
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


def Enforces (z : Supplied u fit h done) (p : Posting v) (R : Event p → Event p → Prop) :=
  let P := ordered (EveningC.SerialCut.program (_root_.W2.Stream.trace u.bytes h.cold p)) R
  (∃ X, Consistent P X) ∧
  ∀ X, Consistent P X → Running z p R X ∧ ∀ i j, Decision p n i j → X.cause i j

theorem enforce_iff (fixed0 : OnGraph z) :
    Enforces z p R ↔ Acyclic R ∧ Builds u h.cold p R ∧
      ∀ i j, Decision p n i j → Chain R i j := by
  have base := finishedExact (R := R) u h.cold p done
  constructor
  · rintro ⟨ex,all⟩
    obtain ⟨free,g⟩ := base.mp ⟨ex,fun _ ok => (all _ ok).1.exactRun⟩
    obtain ⟨X,ok⟩ := ex
    exact ⟨free,g,fun i j dec => (forcedPO (Clocked.serial sch).noRelease ok).mp
      (fun _ good => (all _ good).2 i j dec)⟩
  rintro ⟨free,g,paths⟩
  exact ⟨(base.mpr ⟨free,g⟩).1,fun _ ok =>
    ⟨running fixed0 g ok,fun i j edge => (paths i j edge).causal ok⟩⟩

local notation "model0" => W2.Rise.model u fit h done

theorem contained_iff (main : Endpoint model0)
    (sub : ∀ i j, R i j → closure model0 p i j) :
    Enforces model0 p R ↔ Builds u h.cold p R ∧ ∀ i j, Decision p n i j → R i j := by
  rw [enforce_iff (onGraph main)]
  constructor
  · rintro ⟨_,gen,paths⟩
    refine ⟨gen,?_⟩
    intro i j dec
    have chain := paths i j dec
    cases dec with
    | copy a f => exact direct a main f R sub chain
  rintro ⟨g,all⟩
  refine ⟨?_,g,fun i j e => .edge (all i j e)⟩
  intro i path
  exact (witnessRun main p).exactRun.full.valid.causeIrrefl i (path.enlarge sub)

theorem toggle_iff (main : Endpoint model0) (U : Event p → Event p → Prop) :
    Enforces model0 p (retain u h.cold n U) ↔ ∀ i j, Decision p n i j → U i j := by
  constructor
  · intro good i j dec
    exact (selected_iff U main dec).mp
      ((good.2 _ (runs U main).1.exactRun.full.valid).2 i j dec)
  intro law
  have sub (i j) (e : retain u h.cold n U i j) := subset U model0 (.inl e)
  exact (contained_iff main sub).mpr ⟨keepBase (h := h) U,fun i j e => .inr ⟨e,law i j e⟩⟩

#assert_proof_axioms enforce_iff
#assert_proof_axioms contained_iff
#assert_proof_axioms toggle_iff
#print axioms toggle_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
