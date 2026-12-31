import BStream
import BRecordedFork

/-! The evaluator observes a dense archived column, source/domain 0.
It stops at the first cut covering ticket 4, or exhausts its budget.
No assumed sequence of sites or expected times enters the observer. -/
namespace Q1.Progress.Native.Joint.Observe
open N9.CoordinatorWindow.Projected (activeLane)
open Routed (recorded)

structure Reader where
  inspected : Nat
  copied : Nat
  safe : Nat
  reported : Nat
  tail : Nat
  deriving DecidableEq, Lean.ToJson

def reader (x : World) (r : R) : Reader :=
  let p := (x.endp 0 r).owner
  let v := ForwardCredit.view 0 p
  ⟨v.inspected,v.copied,v.safe,(x.ports 0 r).report 0,p.nvlTail⟩

def bit (q : Nat) (x : World) :=
  let b := ((x.tx 0).lane 0).board
  decide (q < b.ready ∨ b.bits.getLsbD (q-b.ready) = true)

theorem present (q : Nat) (x : World) : bit q x = true ↔ CreditBridge.covered x 0 0 q :=
  decide_eq_true_iff

structure Counters where
  zero : Reader
  seven : Reader
  packed0 : Bool
  marked0 : Bool
  packed4 : Bool
  marked4 : Bool
  held : Option Nat
  cache4 : Nat
  submit : Nat
  publish : Nat
  voteCount : Nat
  issued : Nat
  applied : Nat
  deriving DecidableEq, Lean.ToJson

def observe (x : World) : Counters :=
  ⟨reader x 0,reader x 7,(x.tx 0).packed 0,bit 0 x,(x.tx 0).packed 4,bit 4 x,
    ((x.tx 0).lane 0).held,(x.tx 0).cache 0 (Input.warp 4),(x.wire 0 0).sent,
    x.tails 0 0,rowCount (x.scan 0) 0,(x.scan 0).issued 0,x.heads 0 0⟩

def readCredit (a : Input) (x : World) (o : Attempt) : Option (Nat × Nat) :=
  match o.site with
  | .start _ t =>
    if x.asks a (activeLane 0) o.site = some (.credit 0 0)
    then some (t,creditRead a x o 0 0) else none
  | _ => none

structure Entry where
  past : Counters
  after : Counters
  requested : Option (Nat × Nat)
  deriving Lean.ToJson

def record (a : Input) (x : World) (o : Attempt) (y : World) : Entry :=
  ⟨observe x,observe y,readCredit a x o⟩

def watch (a : Input) (x : World) (o : Attempt) (y : World) : Option Entry :=
  let e := record a x o y
  if e.past = e.after ∧ e.requested = none then none else some e

def order (sites : List Site) (c : D) (i : Nat) :=
  if side i = c then fresh (cycle sites .idle (i/2)) else fresh .idle

abbrev whole := Execute.actual recorded
abbrev trace (c : D) := whole.channel c

theorem offers (c : D) : order (roster (recorded.slice c)) c = (trace c).offer := by
  funext i
  have alt := alternating (Execute.started recorded) c
  unfold order
  split
  · rename_i yes
    have atTurn : turn c (i/2) = i := by rw [← yes,turnAt]
    have eq := alt.offers (i/2)
    rw [atTurn] at eq
    exact eq.symm
  · rename_i no
    exact (alt.other _ no).symm

def collect (c : D) (fuel : Nat) :=
  let a := recorded.slice c
  Stream.run a (bit 4) (watch a) (order (roster a) c) (World.initial a) fuel

theorem faithful (c : D) (fuel : Nat) :
    let out := collect c fuel
    Stream.Exact (trace c) (bit 4) (watch (recorded.slice c)) out ∧
      out.last.attempts ≤ fuel ∧
      (out.last.attempts < fuel → bit 4 out.last.world = true) := by
  unfold collect
  dsimp only
  rw [offers]
  exact Stream.correct (trace c) _ _ _

structure Journal where
  channel : Nat
  limit : Nat
  cut : Nat
  reached : Bool
  reverseLog : List (Nat × Entry)
  deriving Lean.ToJson

def inspect (c : D) (fuel : Nat) : Journal :=
  let out := collect c fuel
  ⟨c.val,fuel,out.last.attempts,bit 4 out.last.world,out.log⟩

#assert_proof_axioms present
#assert_proof_axioms offers
#assert_proof_axioms faithful
end Q1.Progress.Native.Joint.Observe
