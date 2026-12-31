import AMJoinSync

/-! Two independent cut indices. Synchronized visibility is
controlled by the device index l, while the raw posting deadline
at the logical cut k remains k even if l is much smaller. -/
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


open _root_.W2.Stream (Ended take)
open CommVerify.DeepEP.Normal (Use)
variable (t : Issue v → Nat)
local notation "alt" => raw u.bytes h.cold p t

theorem takeSeen (fixed0 : OnGraph z) (p : Posting v) (e : Ended v) (a : Use) (l : Nat) :
    Seen z p l (take p e a) ↔ e.last < l := by
  obtain ⟨x,eq⟩ := Channel.ended h.cold done e
  let port : Channel.Port v n := ⟨e.issue.d,x,.data (.slot a)⟩
  rw [← eq]
  exact (seen_iff fixed0 (i := port.rd p) (a := .inl (port.read z.source))
    (Channel.Image.rd port)).trans (nodeGate fixed0 p x (.slot a) l)

def meet (z : Supplied u fit h done) (p : Posting v) (t : Issue v → Nat)
    (k l : Nat) (i : Event p) :=
  byCut (raw u.bytes h.cold p t) k i ∧ Seen z p l i

theorem meet_iff (fixed0 : OnGraph z) (run : Running z p R X) (k l : Nat) :
    Consistent (maskP orig (meet z p t k l)) (maskX X (meet z p t k l)) ↔
      ∀ e : Ended v, e.last < min k l → t e.issue < k := by
  rw [exactRestriction run.exactRun.full.valid]
  have sources (r) (rd : (sch).access r = .read) := (run.exactRun.full.reads r rd).source
  constructor
  · intro back e early
    have hit : meet z p t k l (take p e (.x 0)) :=
      ⟨(rawTaken u.bytes h.cold p t e (.x 0) k).mpr (by omega),
        (takeSeen fixed0 p e (.x 0) l).mpr (by omega)⟩
    have live := (back _ hit rfl).1
    rw [sources (take p e (.x 0)) rfl] at live
    exact (rawPosted u.bytes h.cold p t (p.done e) (Use.x 0).field k).mp live
  have old := _root_.W2.Stream.spans u.bytes h.cold p
  have back := (exactRestriction old.consistent).mp (_root_.W2.Stream.restriction old k)
  intro due r live rd
  refine ⟨?_,seenBack fixed0 run l _ live.2 rd⟩
  rw [sources r rd]
  rcases r with left | buf | (x|⟨e,a⟩) | rest
  · exact back (.inl left) live.1 rd
  · exact back (.inr (.inl buf)) live.1 rd
  · contradiction
  · have early := (rawTaken u.bytes h.cold p t e a k).mp live.1
    have seen := (takeSeen fixed0 p e a l).mp live.2
    exact (rawPosted u.bytes h.cold p t (p.done e) a.field k).mpr (due e (by omega))
  exact back (.inr (.inr (.inr rest))) live.1 rd

theorem meetAll_iff (fixed0 : OnGraph z) (run : Running z p R X) :
    (∀ k l, Consistent (maskP orig (meet z p t k l)) (maskX X (meet z p t k l))) ↔
      ∀ e : Ended v, t e.issue ≤ e.last := by
  constructor
  · intro all e
    have due := (meet_iff t fixed0 run (e.last+1) (e.last+1)).mp (all _ _) e (by omega)
    omega
  intro law k l
  exact (meet_iff t fixed0 run k l).mpr fun e early => Nat.lt_of_le_of_lt (law e) (by omega)

theorem meetPast_iff (fixed0 : OnGraph z) :
    (∀ k l, Past (maskX X (active sch)) (meet z p t k l)) ↔ Closed z p X ∧ NoBack alt X := by
  constructor
  · intro all
    constructor
    · intro l i j used edge live
      have aj : active alt j := seenActive fixed0 j l live
      exact (all (stamp alt j + 1) l i j ⟨used,aj,edge⟩
        ⟨(inside aj).mpr (Nat.lt_succ_self _),live⟩).2
    intro i j ai aj edge
    have live : Seen z p n j := by rw [seenFull fixed0 (Nat.le_refl n)]; exact aj
    exact Nat.le_of_lt_succ ((inside ai).mp
      (all (stamp alt j + 1) n i j ⟨ai,aj,edge⟩
        ⟨(inside aj).mpr (Nat.lt_succ_self _),live⟩).1)
  rintro ⟨closed,nb⟩ k l i j ⟨ai,aj,edge⟩ ⟨live,seen⟩
  have left : active alt i := ai
  have right : active alt j := aj
  exact ⟨(inside left).mpr (Nat.lt_of_le_of_lt (nb i j left right edge) ((inside right).mp live)),
    closed l i j ai edge seen⟩

#assert_proof_axioms meetPast_iff
#assert_proof_axioms takeSeen
#assert_proof_axioms meet_iff
#assert_proof_axioms meetAll_iff
#print axioms meetAll_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
