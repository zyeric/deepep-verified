import DispatchGate
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

def Base.size : Base → Nat
  | .outX => 256*1536 | .outMeta => 256*8 | .outIds => 256*32 | .outWeights => 256*16
  | .arena => 101376 | .control => 101696

structure Allocation where
  ptr : Base → Nat
  bound : ∀ a, ptr a + a.size ≤ 2^64
  separate : ∀ a b, a ≠ b → ptr a + a.size ≤ ptr b ∨ ptr b + b.size ≤ ptr a

def W32 : Nat := 4294967296

-- Add a shifted byte offset in two halves, retaining the low-word carry.
def pair (p delta : Nat) :=
  let low := p%W32 + delta%W32
  let high := p/W32 + delta/W32 + low/W32
  high%W32 * W32 + low%W32

theorem addPair (p delta : Nat) (ok : p+delta < 2^64) : pair p delta = p+delta := by
  simp only [pair,W32]
  omega

theorem cross : pair 0xfffffff8 8 = 4294967296 ∧
    pair 0xfffffff8 8 ≠ (0xfffffff8+8)%W32 := by decide +kernel

def Inst.fits (u : Inst) := 0 < u.width ∧ u.disp + u.width ≤ u.base.size

theorem fits (j : J) (r : Nat) (hr : r < 256) (l : Lane) (c : Cmd)
    (take : branch j l c) : (instanceAt j r c l).fits := by
  cases c <;> simp [Inst.fits,instanceAt,branch,Cmd.start,Cmd.step,Cmd.base,Cmd.width,
                    Base.size] at * <;> omega

theorem exactByte (a : Allocation) (u : Inst) (hu : u.fits) (i : Nat) (h : i < u.width) :
    pair (a.ptr u.base) u.disp + i = a.ptr u.base + u.disp + i ∧
    a.ptr u.base + u.disp + i < 2^64 ∧
    ∀ other : Base, other ≠ u.base →
      a.ptr u.base + u.disp + i < a.ptr other ∨
      a.ptr other + other.size ≤ a.ptr u.base + u.disp + i := by
  have bound := a.bound u.base
  have endAt := hu.2
  rw [addPair _ _ (by omega)]
  refine ⟨rfl,by omega,?_⟩
  intro other ne
  have := a.separate other u.base ne
  omega

-- Indices before LEA and LEA.HI.X use the low half of IMAD.WIDE.
def offsetOf (j row l : Nat) : Cmd → Nat
  | .putX => (row*96 % W32)*16
  | .putMeta => row*8
  | .putId => ((row*4+l)%W32)*8
  | .putWt => ((row*4+l)%W32)*4
  | .header => (32+j%4)*1584 + 96*16
  | .takeX => (32+j%4)*1584
  | .index => (32+j%4)*1584 + 96*16 + 8 + l*4
  | .weight => (32+j%4)*1584 + 96*16 + 8 + 4*4 + l*4
  | .credit | .last => 101376+2*128+32+7*4

theorem operands (j r : Nat) (l : Lane) (h : r < 256) (c : Cmd) :
    offsetOf j r l c = (instanceAt j r c l).disp := by
  cases c <;> simp [offsetOf,W32,instanceAt,Cmd.start,Cmd.step] <;> omega

theorem machine {b x y z v X} (h : Profile b) (run : Contracts b x y z v X)
    (j : J) (l : Lane) (c : Cmd) (u : Inst) (op : occurs (expectedAt b j) j l c u)
    (a : Allocation) (i : Nat) (hi : i < u.width) :
    u.fits ∧ u.base = c.base ∧ u.pc = c.pc ∧ u.ticket = j.val ∧ u.lane = l.val ∧
    u.disp = offsetOf j (scatter X j l) l c ∧
    pair (a.ptr c.base) (offsetOf j (scatter X j l) l c) + i = a.ptr u.base + u.disp + i ∧
    a.ptr u.base + u.disp + i < 2^64 := by
  obtain ⟨q,rfl⟩ := (coversSite b j l c u).mp op
  have e := run.run h.toLayout
  have lt := (e.correct h j).target.2.2
  rw [e.row h,operands _ _ _ lt]
  have f := fits j _ lt l c q
  have ea := exactByte a _ f i hi
  exact ⟨f,rfl,rfl,rfl,rfl,rfl,ea.1,ea.2.1⟩

#assert_proof_axioms cross
#assert_proof_axioms machine
#assert_proof_axioms exactByte
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch
