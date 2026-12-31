import AHReportGap

/-! History matters even at exactly equal terminal states of two
finite prefixes. The next zero report erases the difference in the
minimum, not the earlier nonendpoint read. -/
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

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Gap
open N9.CoordinatorWindow.Projected (activeLane)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
theorem facts21 :
    (board (sample 0) 0 21).cursor = 2 ∧ (board (sample 1) 0 21).cursor = 2 ∧
    (board (sample 0) 0 21).exited = false ∧ (board (sample 1) 0 21).exited = false ∧
    (board (sample 0) 0 21).flags.isNone = true ∧ (board (sample 1) 0 21).flags.isNone = true ∧
    (∀ l : L, (board (sample 0) 0 21).sample l = some 0) ∧
    (∀ l : L, (board (sample 1) 0 21).sample l = some 0) ∧
    (∀ x : Fin 2, ∀ j : Fin 3, (board (sample x.val) 0 (18+j.val)).cursor < 8) := by
  decide +kernel

def data (x : World) := (x.tx,x.endp,x.wire,x.scan 1,(x.scan 0).issued)

theorem internal (site : u.site i = .scan 0) (small : (board u 0 i).cursor < 8) :
    data (u.state (i+1)) = data (u.state i) := by
  have same : ∀ d, (board u d (i+1)).issued = (board u d i).issued := by
    intro d
    unfold board
    rcases two d with rfl|rfl
    · rw [Extra.scanStep 0 i site]
      change ((board u 0 i).tick _ _).issued = (board u 0 i).issued
      cases live : (board u 0 i).exited <;>
        cases held : (board u 0 i).flags <;>
          simp [Scanner.tick,small,held,live,Scanner.observe,Scanner.visit]
    rw [Extra.scanFrame 1 i (by simp [site])]
  have wires : (u.state (i+1)).wire = (u.state i).wire := by
    funext d s
    have fixed := congrFun (same d) s
    rw [board,u.next,site] at fixed
    rw [u.next,site]
    simp only [World.advance,Site.wire,Wire.attempt] at fixed ⊢
    rw [fixed]
    simp [Wire.credit,board]
  have frame : (u.state (i+1)).scan 1 = (u.state i).scan 1 :=
    Extra.scanFrame 1 i (by simp [site])
  have is := same 0
  unfold board at is
  rw [data,wires,frame,is,u.next,site]
  rfl

theorem unchanged21 (x : Fin 2) : data ((sample x.val).state 21) = data ((sample x.val).state 18) := by
  have small := facts21.2.2.2.2.2.2.2.2 x
  have one := internal (u := sample x.val) (i := 18) rfl (small 0)
  have two' := internal (u := sample x.val) (i := 19) rfl (small 1)
  have three := internal (u := sample x.val) (i := 20) rfl (small 2)
  exact three.trans (two'.trans one)

theorem world {x y : World} (same : data x = data y)
    (cur : (x.scan 0).cursor = (y.scan 0).cursor) (stop : (x.scan 0).exited = (y.scan 0).exited)
    (flags : (x.scan 0).flags = (y.scan 0).flags) (head : (x.scan 0).sample = (y.scan 0).sample) :
    x = y := by
  simp only [data,Prod.mk.injEq] at same
  obtain ⟨tx,endp,wire,other,issued⟩ := same
  have scan : x.scan = y.scan := by
    funext d
    rcases two d with rfl|rfl
    · generalize x.scan 0 = p, y.scan 0 = q at cur stop flags head issued ⊢
      cases p; cases q
      simp only [Scanner.mk.injEq]
      exact ⟨issued,stop,cur,flags,head⟩
    exact other
  cases x; cases y
  simp only [World.mk.injEq]
  exact ⟨tx,wire,endp,scan⟩

theorem sameWorld : (sample 0).state 21 = (sample 1).state 21 := by
  obtain ⟨c0,c1,t0,t1,f0,f1,h0,h1,_⟩ := facts21
  apply world _ (c0.trans c1.symm) (t0.trans t1.symm)
    ((Option.isNone_iff_eq_none.mp f0).trans (Option.isNone_iff_eq_none.mp f1).symm)
    (funext fun l => (h0 l).trans (h1 l).symm)
  have prev := congrArg data (same 0 1 18 (Nat.le_refl _))
  exact (unchanged21 0).trans (prev.trans (unchanged21 1).symm)

theorem agree (n : Nat) (le : 21 ≤ n) : (sample 0).state n = (sample 1).state n := by
  induction le with
  | refl => exact sameWorld
  | @step i hi ih =>
    have lower : 21 ≤ i := hi
    have eq : (sample 0).offer i = (sample 1).offer i := by
      change choose 0 i = choose 1 i
      simp [choose,show i ≠ 18 by omega]
    rw [(sample 0).next,(sample 1).next]
    unfold Run.site Run.values
    rw [ih,eq]

#assert_proof_axioms sameWorld
#assert_proof_axioms agree
end Gap
end Q1.Progress.CreditBridge.Lift
