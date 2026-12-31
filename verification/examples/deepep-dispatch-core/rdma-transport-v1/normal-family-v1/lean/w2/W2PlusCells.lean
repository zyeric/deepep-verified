import W2Inversion
import W2Saturation
import DSample

/-! A cut interface for a supplied cell graph. It lists the private
and non-output public stages, including the logically billed peer,
without requiring any active row that has not actually reached its
timestamp. The original C reference is an instance at a completed cut. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Past Backed)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

inductive Op
  | landing (f : F)
  | load (f : F)
  | fill (f : F)
  | ready
  | fire
  | pull (f : F)
  | put (u : Use)
  | drain
  | publish
  | consume
  | slot (u : Use)
  | store (w : XWord)
  | tile (w : XWord)
  | finish

def Op.tick (t : Clocks) : Op → Nat
  | .landing _ => t.land
  | .load _ | .fill _ | .ready | .fire | .pull _ | .put _ => t.copy
  | .drain => t.wait
  | .publish => t.publish
  | .consume => t.read
  | .slot _ | .store _ | .tile _ | .finish => t.finish

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
   {d : D}

def Op.event (a : Source v n u) (x : Direct.Row v d n) : Op → a.g.E
  | .landing f => (a.m d).writer x (.rdma f)
  | .load f => (a.m d).read x (.rdma f)
  | .fill f => a.write d x f
  | .ready => (a.w d).ready x
  | .fire => (a.w d).fire x
  | .pull f => a.read d x f
  | .put z => (a.m d).writer x (.slot z)
  | .drain => (a.w d).drain x
  | .publish => (a.w d).publish x
  | .consume => (a.w d).consume x
  | .slot z => (a.m d).read x (.slot z)
  | .store w => (a.m d).writer x (.tile w)
  | .tile w => (a.m d).read x (.tile w)
  | .finish => (a.w d).finish x

def Named (a : Source v n u) (e : a.g.E) (t : Nat) :=
  ∃ d, ∃ x : Direct.Row v d n, ∃ c, EveningC.At x c ∧ ∃ z : Op, e = z.event a x ∧ t = z.tick c

structure Guard (a : Source v n u) (s : Nat → a.g.E → Prop) : Prop where
  named : ∀ e t, Named a e t → ∀ k, s k e ↔ t < k
  grows : ∀ i k, i ≤ k → ∀ e, s i e → s k e
  past : ∀ k, Past a.g.x (s k)
  backed : ∀ k, Backed a.g.p a.g.x (s k)
  full : ∀ k, n ≤ k → ∀ e, s k e

theorem Guard.needed {a : Source v n u} {s} (h : Guard a s) (x : Direct.Row v d n)
    {c : Clocks} (e : EveningC.At x c) (t : Direct.Stage) (f : F)
    (used : Overlay.Uses t f) (k : Nat) : s k ((a.m d).read x t) ↔ c.finish < k := by
  cases t with
  | rdma _ | output _ => exact False.elim used
  | tile w => exact h.named _ _ ⟨d,x,c,e,.tile w,rfl,rfl⟩ k
  | slot u => exact h.named _ _ ⟨d,x,c,e,.slot u,rfl,rfl⟩ k

namespace Canon
open EveningC.Reference EveningC.SerialCut
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (n : Nat)

noncomputable def cells : Source v n u :=
  let t := schedule cold n (fun d => u.bytes d)
  ⟨⟨Event v n,Addr,program t,execution t,consistentAt cold (fun d => u.bytes d) n⟩,
    fun d => mapping v d n,fun d => gear v d n,every (consistentAt cold (fun d => u.bytes d) n)⟩

noncomputable def kept (k : Nat) (e : Event v n) : Prop :=
  n ≤ k ∨ (time cold e).1 < 2*k

theorem limit (x : Direct.Row v d n) {t : Clocks} (l : EveningC.At x t) (z : Op) :
    z.tick t < n := by
  have ord := l.ordered
  have bound := l.ended
  cases z <;> simp only [Op.tick] <;> omega

theorem date (x : Direct.Row v d n) {t : Clocks} (l : EveningC.At x t) (z : Op) :
    (time cold (z.event (cells u cold n) x)).1 / 2 = z.tick t := by
  rw [← ofLine (cold := cold) l]
  cases z with
  | landing f =>
    change (time cold ((mapping v d n).writer x (.rdma f))).1 / 2 = _
    rw [writeTime]
    simp only [start,Op.tick]
    omega
  | put z =>
    change (time cold ((mapping v d n).writer x (.slot z))).1 / 2 = _
    rw [writeTime]
    simp only [start,Op.tick]
    omega
  | store w =>
    change (time cold ((mapping v d n).writer x (.tile w))).1 / 2 = _
    rw [writeTime]
    simp only [start,Op.tick]
    omega
  | _ =>
    simp only [Op.event,Op.tick,cells,Source.write,Source.read,gear,mapping,time,stop]
    omega

theorem guard : Guard (cells u cold n) (kept cold n) := by
  have past : ∀ k, Past (cells u cold n).g.x (kept cold n k) := by
    intro k i j edge inside
    change lt (time cold i) (time cold j) at edge
    unfold kept at *
    unfold lt at edge
    omega
  refine ⟨?_,?_,past,?_,fun _ done _ => Or.inl done⟩
  · rintro _ _ ⟨d,x,c,e,z,rfl,rfl⟩ k
    have eq := date u cold n x e z
    have small := limit n x e z
    unfold kept
    omega
  · intro i k le x seen
    unfold kept at *
    omega
  intro k i live rd
  have step := ((valid cold (fun d => u.bytes d) n).reads i rd).supply
  exact past k _ i step live

#assert_proof_axioms cells
#assert_proof_axioms limit
#assert_proof_axioms date
#assert_proof_axioms guard
#print axioms guard
end Canon
end Q1.Progress.Output.Dispatch.W2.Full
