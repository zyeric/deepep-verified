import FusionConsistent
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Plan

-- A common transaction shape for both actual TMA pairs. The forward
-- transfer spans the whole 1584-byte tile, the receiver only copies X.
inductive Part where
  | forward (c : Col)
  | recv (w : Fin 384)

def Part.rx : Part → Bool
  | .forward _ => false
  | .recv _ => true

def Part.shared : Part → Bank
  | .forward c => .fwd c
  | .recv w => .sink w

def Part.out : Part → Bank
  | .forward c => .slot c
  | .recv w => .result (.x w)

variable (t : Plan) (slots : List Nat)
def fetch (s : Fin 2) (i : Nat) (c : Col) :=
  Ev.read (.wire s c) i (t.f (t.pos s i)+12) 7

def load (j : Nat) (v : Use) :=
  Ev.read (.slot v.col) j (t.r j + lag v) v.lane.val

def service : Part → Nat → Ev
  | .forward c,j => t.fetch (t.owner j) (t.q j) c
  | .recv w,j => t.load j (.x w)

def take : Part → Nat → Ev
  | .forward c,j => .read (.fwd c) j (t.f j+60) 0
  | .recv w,j => .read (.sink w) j (t.r j+61) 0

def notifyAt (side : Bool) (j : Nat) := t.stepAt side j 30
def readyAt (side : Bool) (j : Nat) := t.stepAt side j 40
def waitAt (side : Bool) (j : Nat) := t.stepAt side j 80

noncomputable def group (side : Bool) : GroupEnd (t.program slots) (t.run slots) where
  commit j := t.stepAt side j 50
  wait := t.waitAt side
  owner _ := ownerId side
  issuer _ := ownerId side
  same _ := rfl
  order j := .drain side j

noncomputable def versions (a : Part) : Versions 128 1 (t.program slots) where
  put := Ev.write a.shared
  typed j hj := by
    refine ⟨t.write ?_,by intro bad;contradiction⟩
    cases a <;> exact hj
  cover := by
    intro j hj z wr eq
    rcases t.written wr with ⟨_,_,rfl,_⟩|⟨b,i,rfl,bound⟩
    · exact .inl trivial
    have same : b = a.shared := (Prod.mk.inj eq).1
    subst b
    exact .inr ⟨i,by cases a <;> exact bound,by omega,rfl⟩

noncomputable def tile (good : Consistent (t.program slots) (t.run slots)) (a : Part) :
    Tile 128 (t.program slots) (t.run slots) (t.group slots a.rx) (t.service a)
      (t.notifyAt a.rx) (t.readyAt a.rx) (Ev.write a.out) where
  shared := t.versions slots a
  take := t.take a
  fill j _ := by cases a <;> rfl
  notify j _ := by
    change t.tick a.shared j < t.beginAt a.rx j + 30
    cases a <;> simp [Part.rx,Part.shared,tick,beginAt]
  rd j hj := by
    cases a with
    | forward c => exact ⟨t.typed (.forward _ _ hj),rfl⟩
    | recv w => exact ⟨t.typed (.take _ _ hj),rfl⟩
  emit j := t.stepAt a.rx j 45
  ordered j _ := .resume a.rx j
  localView j _ _ _ := by
    change t.tick a.shared j < t.stamp (t.take a j)
    cases a <;> simp [Part.shared,tick,take,stamp]
  reissue j := t.stepAt a.rx j 8
  next i j lt hj := .reuse a.rx i j lt hj
  localReuse := by
    intro i j _ _ drain again
    change t.stamp (t.take a i) < t.beginAt a.rx i + 80 at drain
    change t.stamp (t.take a i) < t.tick a.shared j
    have next := good.programOrderCausal again
    change t.beginAt a.rx i + 80 < t.beginAt a.rx j + 8 at next
    have shared : t.tick a.shared j = t.beginAt a.rx j+20 := by cases a <;> rfl
    rw [shared];omega
  out := {
    member := fun j _ => .commit a.rx j
    copy := by intro j _;cases a <;> rfl
    drain := by
      intro j _ _ _ _
      change t.stamp (t.take a j) < t.beginAt a.rx j + 80 ∧ t.tick a.out j < t.beginAt a.rx j + 80
      cases a <;> simp [Part.rx,Part.out,take,stamp,beginAt,tick,Sink.writeAt]
  }

end Plan
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
