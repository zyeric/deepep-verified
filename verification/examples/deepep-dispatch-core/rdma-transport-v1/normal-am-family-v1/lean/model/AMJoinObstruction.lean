import AMJoinFamily

/-! Even if all candidates run the *same* steps order, already
agree on every physical cause, are individually past-closed and
satisfy all compatible clocks, one execution reflects the causal
order of every candidate iff there are no visits. -/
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

variable {q : Posting v} {m r : Event q} {e f : Carrier z q}
    {H : Checks q → z.source.g.E} {Y : Execution (Carrier z q) Nat}
    {A : Event q → Event q → Prop} {T : Execution (Event q) Nat}
local notation "later0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "new0" => added z q A H
local notation "shows" => Represents z q

local notation "model0" => W2.Rise.model u fit h done

def Eligible (z : Supplied u fit h done) (p : Posting v) (X : Execution (Event p) Nat) :=
  Running z p (steps u h.cold p) X ∧ Realizes z p z.source.g.x.cause X ∧ Closed z p X ∧
    ∀ C, Joint z p C X ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t

theorem individually (fixed0 : OnGraph z) (binds : Bound z p F) (good : Eligible z p X) :
    ∃ Y, Whole z p (steps u h.cold p) X F Y ∧ ∀ k, Past Y (Live z p k) :=
  (closed_iff fixed0 binds good.1).mpr ⟨good.2.1,good.2.2.1⟩

theorem eligible (main : Endpoint model0) (U : Event p → Event p → Prop) :
    Eligible model0 p (pick model0 U) :=
  ⟨(runs U main).2.1,(runs U main).2.2.1,(runs U main).2.2.2,clockFamily U main⟩

theorem collide (main : Endpoint model0) {d : D} (x : Visit v d n)
    (f : CommVerify.DeepEP.Normal.F) (p : Posting v) :
    ∃ X T, Eligible model0 p X ∧ Eligible model0 p T ∧
      X.cause (probe x p).val (_root_.W2.Stream.load p x.issue f) ∧
      ¬ T.cause (probe x p).val (_root_.W2.Stream.load p x.issue f) ∧
      ∀ q : Posting v, ¬ ∃ Y, AllOrder model0 q Y X ∧ AllOrder model0 q Y T := by
  let i := (probe x p).val
  let j := _root_.W2.Stream.load p x.issue f
  let cut := exceptOne i j
  let keep : Event p → Event p → Prop := fun _ _ => True
  have yes := (selected_iff keep main (.copy x f)).mpr trivial
  have no : ¬ (pick model0 cut).cause i j :=
    fun t => (selected_iff cut main (.copy x f)).mp t rfl rfl
  refine ⟨_,_,eligible main keep,eligible main cut,yes,no,?_⟩
  rintro q ⟨Y,first,last⟩
  let port : Channel.Port v n := ⟨d,x,.data (.rdma f)⟩
  have l := inspectionRep q (probe x p) model0
  have w := (physicalRep (p := p) q port model0).1
  exact no ((last _ _ _ _ l w).mpr ((first _ _ _ _ l w).mp yes))

def EmptyRows (v : Pair.Trace B) (n : Nat) := ∀ d, Visit v d n → False

theorem noCheck (fixed0 : OnGraph z) (un : Unified z q H Y) (none : EmptyRows v n)
    (x : Checks q) : False := by
  obtain ⟨d,_,_,_,_,_,_,_,_,_,_,rec0⟩ := un.records x
  obtain ⟨_,a,_⟩ := selectedPeer un.actual fixed0 un.binds un.run rec0
  exact none d a

theorem emptyAgreement (fixed0 : OnGraph z) (un : Unified z q H Y) (none : EmptyRows v n)
    (ok : Realizes z p z.source.g.x.cause X) : AllOrder z q Y X := by
  rintro i j (e|x) (f|y) ⟨m,l,a⟩ ⟨r,w,b⟩
  · exact (ok i j e f (l.swap.toImage a) (w.swap.toImage b)).trans (un.actual.physical e f).symm
  · exact (noCheck fixed0 un none y).elim
  · exact (noCheck fixed0 un none x).elim
  exact (noCheck fixed0 un none x).elim

theorem universal_iff (main : Endpoint model0) (q : Posting v) :
    (∃ Y, ∀ p X, Eligible model0 p X → AllCuts model0 q Y X) ↔ EmptyRows v n := by
  have fixed0 := onGraph main
  constructor
  · rintro ⟨Y,all⟩ d x
    obtain ⟨X,T,good,other,_,_,bad⟩ := collide main x .mask q
    exact bad q ⟨Y,(atAll_iff fixed0).mp (all q X good),(atAll_iff fixed0).mp (all q T other)⟩
  intro none
  obtain ⟨H,Y,un⟩ := assemble main q
  exact ⟨Y,fun _ _ ok => (atAll_iff fixed0).mpr (emptyAgreement fixed0 un none ok.2.1)⟩

#assert_proof_axioms individually
#assert_proof_axioms eligible
#assert_proof_axioms collide
#assert_proof_axioms noCheck
#assert_proof_axioms emptyAgreement
#assert_proof_axioms universal_iff
#print axioms universal_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
