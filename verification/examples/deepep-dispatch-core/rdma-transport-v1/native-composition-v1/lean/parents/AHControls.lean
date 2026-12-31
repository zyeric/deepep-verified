import AHBounds
import AHCreditGap
import AHEffective
import AHEndGap
import AHReportGap

/-! Non-vacuity and negative controls on actual schedules, using
the frozen B pressure case, launch slicing, and action driver. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open InFlight.Product (May Quick)
namespace Controls
open Cases.Pressure (slow)

theorem slowReader :
    Cases.Pressure.a.rows 0 7 = 0 ∧ Cases.neverDone slow ∧ (∀ i, HistorySafe slow i) ∧
    Eventually (fun i =>
      (slow.state i).tails 0 0 = 4 ∧ issued slow 0 0 i = 0 ∧
      report slow 0 0 7 i = 0 ∧ (∀ r, r ≠ 7 → report slow 0 0 r i = 4) ∧
      ∃ t fs, Coupled slow 0 0 i t fs ∧ ∀ w,
        (¬May (link Cases.Pressure.a 0 0) (Cases.Pressure.a.policy 0) t 0 w 4) ∧
        (¬Quick (link Cases.Pressure.a 0 0) (Cases.Pressure.a.policy 0) t 0 w 4)) := by
  obtain ⟨empty,_,_,never,n,steady⟩ := Cases.Pressure.slowReader
  refine ⟨empty,never,safe _ rfl,n,?_⟩
  intro i hi
  obtain ⟨tails,none,miss,others⟩ := steady i hi
  have ok : Reads slow 0 i := latest slow 0 rfl (fun _ _ => World.latestValues _ _ _)
  obtain ⟨t,f,h⟩ := exactPrefix slow rfl 0 0 _ ok
  have zero : issued slow 0 0 i = 0 := none
  have total : 4 < Cases.Pressure.a.total 0 0 := by rw [Cases.Pressure.counts.1]; decide
  exact ⟨tails,none,miss,others,t,f,h,denied h total (by omega)⟩

theorem shortTail :
    ∃ i, let u := (Pair.client Cases.single).channel 0
      (Pair.client Cases.single).Finished i ∧
      (∀ r, report u 0 0 r i = 1) ∧ ((u.state i).scan 0).exited = true ∧
      issued u 0 0 i = 0 ∧ applied u 0 0 i = 0 ∧ ((u.state i).wire 0 0).grants = [] ∧
      ∃ t f, Coupled u 0 0 i t f ∧ (t.input 0).issued = 0 ∧ (t.input 0).applied = 0 ∧
        (t.input 0).book.cell.stopped = true ∧
        ∀ r, (t.input 0).book.cell.reported r = 1 ∧ (t.input 0).book.done r = 1 := by
  let u := (Pair.client Cases.single).channel 0
  obtain ⟨i,done,_,all⟩ := client Cases.single
  obtain ⟨t,f,h,_,_⟩ := all 0 0
  have endAt : Complete (Cases.single.slice 0) (u.cut i) := done.complete 0
  have exits : ((u.state i).scan 0).exited = true := endAt.exited 0
  have reports (r) : report u 0 0 r i = 1 := endAt.reports 0 r 0
  have hi : issued u 0 0 i ≤ 1 := Nat.le_trans ((u.sound i).issued 0 0 0)
    (Nat.le_of_eq (reports 0))
  have eq : applied u 0 0 i = issued u 0 0 i := (endAt.links 0 0).2.2.2.1
  have ne := noOne (u := u) rfl 0 0 i
  have zero : issued u 0 0 i = 0 := by omega
  have drained := ((u.sound i).wire 0 0).grants
  have paid : ((u.state i).wire 0 0).applied = ((u.state i).scan 0).issued 0 := eq
  rw [paid] at drained
  have fields := h.snapshot.sources 0
  have reached := (InFlight.Product.project h.path 0).2.reachable
  have inv := ForwardCredit.invariant (valid _ 0 0 0) reached
  have stop := fields.scanner.exit.trans exits
  refine ⟨i,done,reports,exits,zero,eq.trans zero,drained.drained,t,f,h,
    fields.scanner.issued.trans zero,fields.applied.trans (eq.trans zero),stop,?_⟩
  intro r
  have finished := ForwardCredit.stopped (valid _ 0 0 0) reached stop r
  exact ⟨(fields.reported inv r).trans (reports r),(inv.aligned r).done.trans finished.2⟩

set_option maxRecDepth 16000 in
theorem blockedWait :
    let x := Cases.inspected 0
    let a := Cases.one
    let y := x.advance a (.run 0 0) (current (x.cut a))
    World.Reach a x ∧ World.Reach a y ∧
    Forward.waiting (x.endp 0 0).owner = true ∧ (y.endp 0 0).owner = (x.endp 0 0).owner ∧
    (row y 0 0 0).safe = 0 ∧ (y.ports 0 0).report 0 = 0 ∧
    (Cases.reported.ports 0 0).report 0 = 1 := by
  intro x a y
  have wait : Forward.waiting (x.endp 0 0).owner = true := Cases.copiesAndStore.1
  have path : World.Reach a y := walk.reach (Cases.routed 0) [.run 0 0]
  have same : y.endp 0 0 = x.endp 0 0 := by
    simp [y,World.advance,Site.port,Endpoint.tick,wait]
  refine ⟨Cases.routed 0,path,wait,congrArg Endpoint.owner same,?_,?_,Cases.copiesAndStore.2.2.1⟩
  · rw [row,same]; unfold x; decide +kernel
  · rw [World.ports,same]; exact Cases.copiesAndStore.2.1

theorem localOnly :
    let a := Cases.omitted.slice 0
    let u := driveRun (show World.Reach a (World.initial a) from .initial)
      (fun _ => fresh (.start 0 0))
    u.cut 1 ≠ u.cut 0 ∧ LocalJoin u 0 ∧
      ∀ d, Coupled u 0 d 1 (cold a 0 d) [] := by
  intro a u
  have change : u.cut 1 ≠ u.cut 0 := by
    intro eq
    have wrong := congrArg (fun q => q.joined 0) eq
    exact Bool.false_ne_true wrong.symm
  have none : Silent u 0 := by
    intro d s; rcases two d with rfl|rfl <;> rcases two s with rfl|rfl <;> decide +kernel
  refine ⟨change,none.joined change,?_⟩
  intro d
  have next : Snapshot d (u.state 1) (cold a 0 d) := by
    have old := coldSnapshot a 0 d
    refine ⟨fun s => ?_,old.outputs⟩
    have prev : Coupled u 0 d 0 (cold a 0 d) [] := .initial rfl
    have ok : ReadAt u d 0 := (latest u d (n := 1) rfl (fun _ _ => World.latestValues _ _ _)) 0
      (Nat.zero_lt_succ _)
    obtain ⟨z,fs,steps,atEnd,actions,_⟩ := prev.step ok
    obtain ⟨k,eq⟩ := noAction prev.path steps ((actions s).trans (none d s))
    have f := atEnd.sources s
    rw [eq] at f
    exact ⟨f.lane,f.bits,f.sent,f.published,f.applied,f.cache,f.scanner,f.queue⟩
  exact Coupled.more (.initial rfl) .initial next (fun s => (none d s).symm)

end Controls

#assert_proof_axioms Controls.slowReader
#assert_proof_axioms Controls.shortTail
#assert_proof_axioms Controls.blockedWait
#assert_proof_axioms Controls.localOnly
end Q1.Progress.CreditBridge.Lift
