import SparseOutput
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map
variable (p : Map)

def Offered := ∀ a : Fin 2, ∀ i : Fin 64,
    Device.offered (Device.route p.d.bs0 p.d.bs1 a 0) i =
      2*(p.t.visit a 0 (i.val/2)).offer+2

def Copied (P : Program Event Addr Nat) (X : Execution Event Nat) (a : Part) (j : Nat) :=
  let w := Event.aux (.write a.shared j)
  P.access (p.service a j) = .read ∧ X.cause (p.service a j) w ∧
  X.cause w (p.notice a.rx j) ∧ X.cause (p.notice a.rx j) (p.ready a.rx j) ∧
  Exact P X (p.take a j) w ∧ P.writeValue (target a j) = X.readValue (p.service a j) ∧
  X.cause (target a j) (p.step a.rx j 650) ∧
  ∀ k, j < k → k < 26 → X.cause (p.take a j) (.aux (.write a.shared k))

def Chain (old : Body) (X : Execution Event Nat) (j : Nat) (w : Fin 384) :=
  let a := p.src j
  let i := p.q j
  let c := (Use.x w).col
  let input := p.fromInput a i c
  let first := p.fetch j c
  let second := Event.nvl (.load j (.x w))
  let out := consume j (.x w)
  X.readValue input = X.readValue first ∧ X.readValue first = X.readValue second ∧
  X.readValue second = X.readValue out ∧
  X.cause input first ∧ X.cause first second ∧ X.cause second out ∧
  Exact (p.program old) X first (.aux (.write (.wire a c) i)) ∧
  Exact (p.program old) X second (.nvl (.put j c)) ∧
  Exact (p.program old) X out (.aux (.write (.result (.x w)) j))

def BeforeReuse (X : Execution Event Nat) (a : Fin 2) (r : Peer) (i j : Nat) :=
  ∀ c, let new := Event.aux (.write (.wire a c) j)
    (∀ m, X.cause (p.flag a r i m) new) ∧
    ∀ u, u < 26 → p.src u = a → p.q u = i → ∀ col, X.cause (p.fetch u col) new

structure Complete (old : Body) (X : Execution Event Nat) : Prop where
  valid : p.Valid
  consistent : Consistent (p.program old) X
  inputs : ∀ a i, i < 64 → ∀ c, p.Origin (p.program old) X a i c
  ids : ∀ a i, i < 64 → ∀ k,
    let c := (Use.idx k).col
    Pack.widen ((p.program old).writeValue (.aux (.write (.wire a c) i))) =
      X.readValue (p.fromInput a i c)
  readers : ∀ a r i, i < 64 → p.Issuance (p.program old) X a r i
  source : ∀ a i, i < 64 → X.readValue (.aux (p.t.peek a 0 i)) =
    Device.offered (Device.route p.d.bs0 p.d.bs1 a 0) i
  credit : ∀ a r i j, i < j → i%4=j%4 → j < 64 →
    p.Funded (p.program old) X a r i j ∧ p.BeforeReuse X a r i j
  gates : ∀ k, k < p.s.m →
    let b := (p.d.periods[k]?).getD ⟨0,0,0,0,0⟩
    X.cause (.aux (p.t.peek b.source 0 b.lo)) (.nvl (.post k))
  forward : ∀ j, j < 26 → ∀ c,
    X.cause (p.flag (p.src j) 0 (p.q j) 1) (p.fetch j c) ∧
    X.cause (p.step false j 650) (p.returned (p.src j) 0 (p.q j)) ∧
    X.cause (p.returned (p.src j) 0 (p.q j)) (.nvl (.post (p.s.own j)))
  copy : ∀ a j, j < 26 → p.Copied (p.program old) X a j
  phases : ∀ j, j < 26 → ∀ early,
    Phase.hit 1584 (List.finRange 1584) early (Phase.clean j) = some (Phase.clean (j+1)) ∧
    Phase.hit 1536 (List.finRange 1536) early (Phase.clean j) = some (Phase.clean (j+1))
  fits : p.s.FitsRun p.s.payload old (down X)
  ring : p.s.Safe p.s.payload old (down X)
  word : ∀ j, j < 26 → ∀ w, p.Chain old X j w
  output : p.Output X
end Map

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h
variable {f : Nat → Nat} (sel : p.s.Picks f)
include sel

variable (old : Body)

omit sel in
theorem protectedWire (a : Fin 2) (r : Peer) {i j}
    (lt : i < j) (same : i%4=j%4) (hj : j < 64) :
    p.BeforeReuse (p.run old f) a r i j := by
  intro c
  constructor
  · intro m
    have := h.before a r (i:=i) (by omega)
    have := h.inspect a r (i:=i) (by omega)
    have := h.reuse a r lt same hj
    change p.inspectAt a r i < p.t.host a j+13
    omega
  · intro u hu eq id col
    subst a;subst i
    have := h.hitAt u hu
    have := h.before (p.src u) 0 (i:=p.q u) (by omega)
    have := h.reuse (p.src u) 0 lt same hj
    change p.beginAt false u + 100 < p.t.host (p.src u) j+13
    omega

theorem chain (j : Nat) (hj : j < 26) (w : Fin 384) :
    p.Chain old (p.run old f) j w := by
  let c := (Use.x w).col
  have v : c.val < 384 := w.isLt
  have same : p.raw (p.src j) (p.q j) c = p.valueAt (p.src j) (p.q j) c := by
    simp [raw,show ¬386 ≤ c.val by omega]
  refine ⟨same,(h.carry j hj c).symm,rfl,?_,?_,?_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · have q := h.hitAt j hj
    have := h.before (p.src j) 0 q.1
    change p.t.host (p.src j) (p.q j) < p.beginAt false j+100
    omega
  · have deliver := h.shape.delivered (h.ringRun sel old) j (h.sizeAt hj) (.x w)
    change p.beginAt false j+100 < 100*p.s.rx j (.x w)
    change 100*p.s.tx j < 100*p.s.rx j (.x w) at deliver
    rw [h.tx j hj] at deliver;omega
  · change 100*p.s.rx j (.x w) < 100000002
    rw [h.rx j hj]
    have lim : p.s.done j < 10000 := h.limit ⟨j,hj⟩
    simp [beginAt,Four.lag];omega

theorem close (offers : p.Offered) : p.Complete old (p.run old f) where
  valid := h
  consistent := h.consistent sel old
  inputs := h.origin old f
  ids a i hi k := (h.restore a i hi k).2
  readers := h.issuance old f
  source a i hi := (offers a ⟨i,hi⟩).symm
  credit a r _ _ lt eq hj := ⟨h.funded old f a r lt eq hj,h.protectedWire old a r lt eq hj⟩
  gates k hk := by
    let b := (p.d.periods[k]?).getD ⟨0,0,0,0,0⟩
    have h0 : p.attached k := h.periods ⟨k,hk⟩
    have lo : b.lo < b.upto := h0.2.2.1
    have hi : b.upto ≤ min 64 (b.lo+4) := h0.2.2.2.1
    have atK : (p.t.visit b.source 0 (b.lo/2)).work = 10000*p.s.reserve k+20 :=
      h0.2.2.2.2.2.2.1
    have := h.before b.source 0 (i:=b.lo) (by omega)
    have := h.shape.bounds k hk
    change (p.t.visit b.source 0 (b.lo/2)).observe < 100*(100*p.s.post k)
    omega
  forward j hj c := by
    obtain ⟨_,a,_,b,g⟩ := h.fetched old f j hj c
    exact ⟨a,b,g⟩
  copy a j hj := h.relay old f sel a j hj
  phases j _ early := ⟨Phase.success (List.nodup_finRange _) List.length_finRange early j,
    Phase.success (List.nodup_finRange _) List.length_finRange early j⟩
  fits := h.ringRun sel old
  ring := h.shape.safe (h.ringRun sel old)
  word := h.chain sel old
  output := h.output (h.consistent sel old) (h.ringRun sel old).2.1 (h.ringRun sel old).2.2

#assert_proof_axioms close
end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
