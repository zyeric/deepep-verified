import SparseWords
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map
variable (p : Map)

variable (old : Body) (f : Nat → Nat)
def notice (side : Bool) (j : Nat) := p.step side j 200
def ready (side : Bool) (j : Nat) := p.step side j 240

noncomputable def group (side : Bool) : GroupEnd (p.program old) (p.run old f) where
  commit j := p.step side j 300
  wait j := p.step side j 650
  owner _ := if side then 448 else 224
  issuer _ := if side then 448 else 224
  same _ := rfl
  order j := .drain side j

noncomputable def versions (a : Part) : Versions 26 1 (p.program old) where
  put j := .aux (.write a.shared j)
  typed j hj := by
    refine ⟨p.write (b:=a.shared) (i:=j) ?_,by intro bad;contradiction⟩
    cases a <;> exact hj
  cover := by
    intro j hj z wr eq
    cases z with
    | nvl => cases eq
    | aux e =>
      obtain ⟨b,i,rfl,hi⟩ := p.written (e:=e) wr
      have same : b = a.shared := (Prod.mk.inj (Sum.inr.inj eq)).1
      subst b
      exact .inr ⟨i,by cases a <;> exact hi,by omega,rfl⟩
end Map
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h

variable (old : Body) (f : Nat → Nat)
omit h in
noncomputable def tile (h : p.Valid) (sel : p.s.Picks f) (a : Part) :
    Tile 26 (p.program old) (p.run old f) (p.group old f a.rx) (p.service a)
      (p.notice a.rx) (p.ready a.rx) (target a) where
  shared := p.versions old a
  take := p.take a
  fill j hj := by
    cases a with
    | forward c => exact h.carry j hj c
    | recv w => rfl
  notify j _ := by
    change p.tick a.shared j < p.beginAt a.rx j + 200
    cases a <;> simp [Part.rx,Part.shared,tick]
  rd j hj := ⟨p.typed (.take a j hj),rfl⟩
  emit j := p.step a.rx j 280
  ordered j _ := .resume a.rx j
  localView j _ _ _ := by
    change p.tick a.shared j < p.beginAt a.rx j + 410
    cases a <;> simp [Part.shared,Part.rx,tick]
  reissue j := p.reissue f a.rx j
  next i j lt hj := .reuse a.rx i j f sel lt hj
  localReuse := by
    intro i j lt hj _ _
    change p.beginAt a.rx i + 410 < p.tick a.shared j
    have := h.gap a.rx lt hj
    cases a <;> simp only [Part.rx,Part.shared,tick] at * <;> omega
  out := {
    member := fun j _ => .commit a.rx j
    copy := by intro j _;cases a <;> rfl
    drain := by
      intro j hj _ _ _
      change p.beginAt a.rx j + 410 < p.beginAt a.rx j + 650 ∧
        p.time f (target a j) < p.beginAt a.rx j + 650
      cases a <;> simp [Part.rx,target,time,ringTime,Shape.stamp,h.tx j hj,stamp,tick,finalAt]
  }

omit h in
theorem resume (side : Bool) (j : Nat) (_ : j < 26) :
    (p.run old f).cause (p.notice side j) (p.ready side j) :=
  Nat.add_lt_add_left (by decide : 200 < 240) _

theorem relay (sel : p.s.Picks f) (a : Part) (j : Nat) (hj : j < 26) :
    let X := p.run old f
    let P := p.program old
    let w := Event.aux (.write a.shared j)
    P.access (p.service a j) = .read ∧ X.cause (p.service a j) w ∧
    X.cause w (p.notice a.rx j) ∧ X.cause (p.notice a.rx j) (p.ready a.rx j) ∧
    Exact P X (p.take a j) w ∧ P.writeValue (target a j) = X.readValue (p.service a j) ∧
    X.cause (target a j) (p.step a.rx j 650) ∧
    ∀ k, j < k → k < 26 → X.cause (p.take a j) (.aux (.write a.shared k)) := by
  let b := h.tile old f sel a
  have go := resume (p:=p) old f a.rx
  have e := b.relay (h.consistent sel old) go j hj
  refine ⟨?_,?_,b.notify j hj,go j hj,e.1,e.2.1,e.2.2,fun k lt hk => b.safe j k lt hk⟩
  · cases a with
    | forward c => exact p.typed (.fetch j c hj)
    | recv w =>
      change p.s.access (.load j (.x w)) = .read
      simp [Shape.access,h.sizeAt hj]
  · change p.time f (p.service a j) < p.tick a.shared j
    cases a with
    | forward c => exact Nat.add_lt_add_left (by decide : 100 < 150) _
    | recv w =>
      change 100*p.s.rx j (.x w) < p.beginAt true j+150
      rw [h.rx j hj];simp [Four.lag]

#assert_proof_axioms relay
end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
