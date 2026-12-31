import ChainTmaLedger
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Q.Tma
open CommVerify.Completion
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

-- Event ordinals below count transfers on one warp, independently of
-- source-domain ticket numbers. The order relation is supplied by the
-- enclosing execution. It need not order distinct bytes or arrival vs
-- notification. "early" selects a serialization of the count updates.
inductive Part (bytes : Nat)
  | start
  | fetch (b : Fin bytes)
  | fill (b : Fin bytes)
  | notify
  | arrive
  | wait (l : Lane)
  | issue
  | pull (b : Fin bytes)
  | store (b : Fin bytes)
  | full
  | join

abbrev Rel (bytes : Nat) := Nat → Part bytes → Nat → Part bytes → Prop

variable {q : Q} {n : Nat} {r : Trace q n} {R : Rel n}

structure Pipe (r : Trace q n) (R : Rel n) : Prop where
  good : r.Good
  trans : ∀ {i a j b k c}, R i a j b → R j b k c → R i a k c
  irrefl : ∀ i a, ¬R i a i a
  beginFetch : ∀ j : q.I, ∀ b ∈ r.serviced j,
    R j.val .start (r.incoming j).ordinal (.fetch b)
  writeShared : ∀ j, ∀ b ∈ r.serviced j,
    R (r.incoming j).ordinal (.fetch b) (r.incoming j).ordinal (.fill b)
  completeTx : ∀ j, ∀ b ∈ r.serviced j,
    R (r.incoming j).ordinal (.fill b) (r.incoming j).ordinal .notify
  arrive : ∀ j : q.I, R j.val .start j.val .arrive
  afterArrive : ∀ j : q.I, ∀ l, R j.val .arrive (r.observed l j) (.wait l)
  -- Hardware contract for a successful acquire at the matching barrier.
  afterNotify : ∀ j l, R (r.observed l j) .notify (r.observed l j) (.wait l)
  launch : ∀ j : q.I, R (r.observed 0 j) (.wait 0) j.val .issue
  capture : ∀ j : q.I, ∀ b, R j.val .issue (r.outgoing j).copy.ordinal (.pull b)
  writeGlobal : ∀ j b, R (r.outgoing j).copy.ordinal (.pull b) (r.outgoing j).copy.ordinal (.store b)
  -- The projection retains the issuing lane's wait. Empty waits on the
  -- other lanes do not satisfy this premise. A read-only wait is weaker.
  completeStore : ∀ j : q.I, ∀ b, (r.outgoing j).effects.done .full = true →
    R (r.outgoing j).copy.ordinal (.store b) j.val .full
  finish : ∀ j : q.I, R j.val .full j.val .join
  allWait : ∀ j : q.I, ∀ l, R (r.observed l j) (.wait l) j.val .join
  reissue : ∀ i j : q.I, i.val+1=j.val → R i.val .join j.val .start

namespace Pipe
variable (p : Pipe r R)
include p

theorem started (j : q.I) (b : Fin n) : R j.val .start j.val (.fetch b) := by
  have a := p.beginFetch j b ((p.good.transaction j).2.2.1 b)
  rwa [(p.good.generation j 0).1] at a

theorem land (j : q.I) (b : Fin n) : R j.val (.fetch b) j.val (.fill b) := by
  have a := p.writeShared j b ((p.good.transaction j).2.2.1 b)
  rwa [(p.good.generation j 0).1] at a

theorem resumed (j : q.I) (b : Fin n) (l : Lane) : R j.val (.fill b) j.val (.wait l) := by
  have a := p.completeTx j b ((p.good.transaction j).2.2.1 b)
  have k := p.afterNotify j l
  obtain ⟨u,v,_⟩ := p.good.generation j l
  rw [u] at a
  rw [v] at k
  exact p.trans a k

theorem ready (j : q.I) (b c : Fin n) : R j.val (.fill b) j.val (.pull c) := by
  have a := p.launch j
  have k := p.capture j c
  obtain ⟨_,u,v,_⟩ := p.good.generation j 0
  rw [u] at a
  rw [v] at k
  exact p.trans (p.resumed j b 0) (p.trans a k)

theorem copy (j : q.I) (b : Fin n) : R j.val (.pull b) j.val (.store b) := by
  have a := p.writeGlobal j b
  rwa [(p.good.generation j 0).2.2.1] at a

theorem drained (j : q.I) (b : Fin n) : R j.val (.store b) j.val .full := by
  obtain ⟨u,eq⟩ := (p.good.full j).2.2.2
  have a := p.completeStore j b (by rw [eq];rfl)
  rwa [(p.good.generation j 0).2.2.1] at a

theorem through (j : q.I) (b : Fin n) : R j.val (.fetch b) j.val .full :=
  p.trans (p.land j b) (p.trans (p.ready j b b) (p.trans (p.copy j b) (p.drained j b)))

-- Every waiter has passed this generation before the next one starts,
-- even if the next hit comes from a different domain after arbitrary misses.
theorem noLap (i j : q.I) (l : Lane) (eq : i.val+1 = j.val) :
    R i.val (.wait l) j.val .start := by
  have a := p.allWait i l
  rw [(p.good.generation i l).2.1] at a
  exact p.trans a (p.reissue i j eq)

theorem retireNext (i j : q.I) (a b : Fin n) (eq : i.val+1 = j.val) :
    R i.val (.pull a) j.val (.fill b) :=
  p.trans (p.copy i a) (p.trans (p.drained i a) (p.trans (p.finish i)
    (p.trans (p.reissue i j eq) (p.trans (p.started j b) (p.land j b)))))

end Pipe

-- A topological witness for the local constraints only. No caller is
-- required to use this total order in the safety theorems.
def rank (i : Nat) (early : Nat → Bool) : Part n → Nat
  | .start => 0 | .fetch _ => 1 | .fill _ => 2
  | .notify => if early i then 3 else 4
  | .arrive => if early i then 4 else 3
  | .wait _ => 5 | .issue => 6 | .pull _ => 7 | .store _ => 8
  | .full => 9 | .join => 10

def order (early : Nat → Bool) : Rel n := fun i u j v =>
  i<j ∨ i=j ∧ rank i early u < rank j early v

theorem schedule (early : Nat → Bool) (src dst : q.I → Nat) (tile : Nat)
    (pos : 0<n) (gran : n%16=0) (le : n≤1048575) :
    Pipe (Trace.build q n (fun j => early j.val) src dst tile) (order early) where
  good := Trace.good _ _ _ _ pos gran le
  trans := by intros;unfold order at *;omega
  irrefl := by intro i a;unfold order;omega
  beginFetch _ _ _ := .inr ⟨rfl,by simp [rank]⟩
  writeShared _ _ _ := .inr ⟨rfl,by simp [rank]⟩
  completeTx j _ _ := .inr ⟨rfl,by cases u : early j.val <;> simp [rank,Trace.build,u]⟩
  arrive _ := .inr ⟨rfl,by simp only [rank];split <;> omega⟩
  afterArrive _ _ := .inr ⟨rfl,by simp only [rank];split <;> omega⟩
  afterNotify _ _ := .inr ⟨rfl,by simp only [rank];split <;> omega⟩
  launch _ := .inr ⟨rfl,by simp [rank]⟩
  capture _ _ := .inr ⟨rfl,by simp [rank]⟩
  writeGlobal _ _ := .inr ⟨rfl,by simp [rank]⟩
  completeStore _ _ _ := .inr ⟨rfl,by simp [rank]⟩
  finish _ := .inr ⟨rfl,by simp [rank]⟩
  allWait _ _ := .inr ⟨rfl,by simp [rank]⟩
  reissue _ _ eq := .inl (by omega)

#assert_proof_axioms Pipe.through
#assert_proof_axioms Pipe.noLap
#assert_proof_axioms Pipe.retireNext
#assert_proof_axioms schedule

end CommVerify.DeepEP.Normal.Q.Tma
