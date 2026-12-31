import AMJoinClient

/-! Remove exactly one selected check-to-load edge. Even if all
other decisions and all supplied physical comparisons are available,
there is no alternate path through a different field or a later write. -/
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

open _root_.W2.Stream (load)
open EveningC.SerialCut (prior)
variable {d : D} (x : Visit v d n)
local notation "model0" => W2.Rise.model u fit h done
local notation "test0" => Subtype.val (probe x p)
local notation "mask0" => load p (Visit.issue x) CommVerify.DeepEP.Normal.F.mask
local notation "ord0" => closure model0 p
local notation "mainX" => witness model0 p

theorem noLoads (main : Endpoint model0) (g f : CommVerify.DeepEP.Normal.F) :
    ¬ (mainX).cause (load p x.issue g) (load p x.issue f) := by
  let a : Channel.Port v n := ⟨d,x,.data (.rdma g)⟩
  let b : Channel.Port v n := ⟨d,x,.data (.rdma f)⟩
  intro edge
  have bad := (reflects main p _ _ _ _ (.rd a) (.rd b)).mp edge
  let m := EveningC.Reference.mapping v d n
  have old := (cellCause_iff u fit h done (m.read x.row (.rdma g)) (m.read x.row (.rdma f))).mp bad
  exact EveningC.SerialCut.irrefl (EveningC.Reference.time h.cold (m.read x.row (.rdma f))) old

theorem decisionLoad (e : Decision p n test0 j) :
    ∃ g, j = load p x.issue g := by
  have act : EveningC.Reuse.Access (v.channel x.row.item.point.channel) d x.row.item.source
      x.row.r x.row.item.ticket .metadata x.clock.inspect := .inspect x.line.path.inspect
  obtain ⟨y,id,hit⟩ := (decisionAt (p := p) act j).mp e
  have same := visitOfIdentity id ((identifiedProbe p act x).mpr rfl)
  subst y
  exact hit

theorem aboveMask (main : Endpoint model0)
    (edge : localOrder (EveningC.SerialCut.program sch) test0 j) :
    (mainX).cause mask0 j := by
  have reads0 := checkReads u h.cold (probe x p)
  have write := read_left reads0 edge
  have span := _root_.W2.Stream.spans u.bytes h.cold p
  have rd := _root_.W2.Stream.loadActive u.bytes h.cold p x.issue .mask
  have src := span.spans mask0 rd
  have old := span.spans test0 reads0
  have same : (sch).fromWrite test0 = (sch).fromWrite mask0 := rfl
  have early : prior sch ((sch).fromWrite mask0) j := by
    rw [← same]
    exact EveningC.SerialCut.trans old.supply edge.1
  have site : (sch).addr ((sch).fromWrite mask0) = (sch).addr j := by
    rw [← same]
    exact old.alias.trans edge.2.1
  have conflict0 : conflict (EveningC.SerialCut.program sch) mask0 j :=
    ⟨src.alias.symm.trans site,.inr ⟨rd,write⟩⟩
  apply ((ordinary main p).exactRun.directions mask0 j conflict0).mpr
  rcases src.separated j write (site.symm.trans src.alias) with eq|back|after
  · rw [eq] at early
    exact (EveningC.SerialCut.irrefl _ early).elim
  · exact (EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans early back)).elim
  exact after

theorem firstStep (main : Endpoint model0) (e : ord0 test0 j) :
    (mainX).cause mask0 j ∨ ∃ g, j = load p x.issue g := by
  have no : ¬ Sends p (model0).source test0 j := by
    rintro ⟨w,_,hit,_⟩
    exact ((((onGraph main).images p).domain _).mp ⟨w,hit⟩).2 (probe x p).property
  rcases e with ((adj|dep)|check)|sent0
  · exact .inl (aboveMask x main adj.1)
  · exact (no (selected _ h.cold done dep)).elim
  · exact .inr (decisionLoad x check)
  exact (no sent0).elim

theorem direct (main : Endpoint model0) (f : CommVerify.DeepEP.Normal.F) :
    Deps.DirectOnly ord0 test0 (load p x.issue f) := by
  intro S sub path
  rcases path.head with ok|⟨j,e,tail⟩
  · exact ok
  have rest : (mainX).cause j (load p x.issue f) := tail.enlarge sub
  rcases firstStep x main (sub _ _ e) with left|⟨g,rfl⟩
  · exact (noLoads x main .mask f ((ordinary main p).exactRun.full.valid.causeTrans left rest)).elim
  exact (noLoads x main g f rest).elim

#assert_proof_axioms noLoads
#assert_proof_axioms decisionLoad
#assert_proof_axioms aboveMask
#assert_proof_axioms firstStep
#assert_proof_axioms direct
#print axioms direct
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
