import ParamRecord
import DispatchAddress
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch (Cmd Inst Base idUnique addPair W32)
namespace Q
variable {q : Q}

-- These are three specific instrumented builds. No PCs for the upstream binary.
inductive Image
  | observed | strong | sampled
def pc (img : Image) (c : Cmd) : Nat :=
  match img with
  | .observed => c.pc
  | .strong => match c with
    | .header => 0xa470 | .credit => 0xc060 | .last => 0xc140 | .putMeta => 0xb470
    | .takeX => 0xa6d0 | .putX => 0xab30 | .index => 0xb520 | .weight => 0xb690
    | .putId => 0xb890 | .putWt => 0xb9f0
  | .sampled => match c with
    | .header => 0xa560 | .credit => 0xc150 | .last => 0xc230 | .putMeta => 0xb560
    | .takeX => 0xa7c0 | .putX => 0xac20 | .index => 0xb610 | .weight => 0xb780
    | .putId => 0xb980 | .putWt => 0xbae0

theorem pcUnique (img : Image) (c k : Cmd) (eq : pc img c = pc img k) : c = k := by
  cases img <;> cases c <;> cases k <;> first | rfl | contradiction

structure Port where
  ch : Fin 2
  peer : Fin 8
  localRank : Fin 8

def Port.index (z : Port) := 8*z.ch.val+z.peer.val
def Port.slot (z : Port) (j : q.I) := (z.index*q.capacity+j.val%q.capacity)*1584
def Port.head (z : Port) (q : Q) := 16*q.capacity*1584+256+4*(8*z.ch.val+z.localRank.val)
def Port.tail (z : Port) (q : Q) := 16*q.capacity*1584+320+4*z.index
def Port.start (z : Port) (q : Q) (s : D) := 16*q.capacity*1584+8*z.index+4*s.val

def disp (z : Port) (j : q.I) (row : Nat) (l : Lane) : Cmd → Nat
  | .header => z.slot j+1536
  | .index => z.slot j+1544+4*l.val
  | .weight => z.slot j+1560+4*l.val
  | .takeX => z.slot j
  | .putMeta => 8*row
  | .putX => 1536*row
  | .putId => 32*row+8*l.val
  | .putWt => 16*row+4*l.val
  | .last | .credit => z.head q

def effective (z : Port) (j : q.I) (row : Nat) (l : Lane) : Cmd → Nat
  | .takeX => ((z.index*q.capacity+j.val%q.capacity)%W32)*1584
  | .header => ((z.index*q.capacity+j.val%q.capacity)%W32)*1584+96*16
  | .index => ((z.index*q.capacity+j.val%q.capacity)%W32)*1584+96*16+8+4*l.val
  | .weight => ((z.index*q.capacity+j.val%q.capacity)%W32)*1584+96*16+8+16+4*l.val
  | .putMeta => row*8
  | .putX => ((row*96)%W32)*16
  | .putId => ((row*4+l.val)%W32)*8
  | .putWt => ((row*4+l.val)%W32)*4
  | .last | .credit => 16*q.capacity*1584+2*128+32*z.ch.val+z.localRank.val*4

-- Sufficient bounds for this instruction slice. Allocation extent and disjointness
-- are separate from arithmetic safety.
def small (p : Prefix) (q : Q) :=
  q.n + q.capacity < 2^31 ∧ 16*q.capacity*1584+384 < 2^31 ∧
  ∀ s : D, -(2^31 : Int) < p.finish s ∧ (q.base s + (q.targets s).length)*96 < W32

instance (p : Prefix) (q : Q) : Decidable (small p q) := by unfold small;infer_instance

theorem safe {p : Prefix} (h : q.Valid) (hp : p.matchesQ q) (hs : small p q)
    (s : D) (j : q.I) (l : Lane) :
    -(2^31 : Int) < p.start s ∧ -p.finish s < 2^31 ∧
    p.seed s + p.width s < 2^31 ∧ p.r0 l.val < 2^31 ∧
    r70 j ≤ r69 j ∧ r69 j < 2^31 ∧ j.val+q.capacity < 2^31 := by
  rw [(hp s).2.1,p.amount hp,p.remaining hp h]
  obtain ⟨a,_,b⟩ := hs
  obtain ⟨c,d⟩ := b s
  have e := (hp s).1.2.1
  obtain ⟨f,g,_⟩ := h.partition j
  have k := q.past j
  unfold W32 at d
  unfold r70 r69
  omega

theorem evalAddr {p : Prefix} (h : q.Valid) (hs : small p q) (z : Port)
    (j : q.I) (l : Lane) (c : Cmd) :
    effective z j (q.toRoute.row j) l c = disp z j (q.toRoute.row j) l c := by
  have sz := (hs.2.2 (q.src j)).2
  have lt := h.route.bound j
  have a : q.toRoute.row j * 96 < W32 := by unfold Route.row;omega
  have b : z.index < 16 := by unfold Port.index;omega
  have k := Nat.mul_le_mul_right q.capacity b
  rw [Nat.succ_mul] at k
  have sl := Nat.mod_lt j.val h.positive
  have cap := hs.2.1
  have idx : z.index*q.capacity+j.val%q.capacity < W32 := by unfold W32;omega
  unfold W32 at a
  cases c <;> simp [effective,disp,Port.slot,Port.head,W32] <;> omega

def inst (img : Image) (z : Port) (j : q.I) (l : Lane) (c : Cmd) : Inst :=
  ⟨pc img c,l.val,j.val,c.base,disp z j (q.toRoute.row j) l c,c.width⟩

theorem byteAddress {p : Prefix} {h : q.Valid} {d : Input} {v : Values q} {e : q.Ex}
    (r : Run d h v e) (hp : p.matchesQ q) (hs : small p q)
    (img : Image) (z : Port) (j : q.I) (l : Lane) (c : Cmd) (ptr i : Nat)
    (limit : ptr+(inst img z j l c).disp+c.width ≤ 2^64) (hi : i<c.width) :
    N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch.pair ptr (effective z j (scatter e p j l) l c) + i =
      ptr+(inst img z j l c).disp+i ∧ ptr+(inst img z j l c).disp+i < 2^64 := by
  rw [r.shuffle hp,evalAddr h hs]
  unfold inst at *
  simp only at *
  rw [addPair _ _ (by omega)]
  exact ⟨rfl,by omega⟩
#assert_proof_axioms safe
#assert_proof_axioms byteAddress
end Q
end CommVerify.DeepEP.Normal
