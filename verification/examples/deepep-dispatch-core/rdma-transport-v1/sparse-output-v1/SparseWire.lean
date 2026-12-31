import SparseMarks
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map
variable (p : Map)

def flag (a : Fin 2) (r : Peer) (i : Nat) (m : Fin 2) : Event :=
  .aux (.read (.wire a (Use.header 0 m).col) i (p.inspectAt a r i) r.val)
def returned (a : Fin 2) (r : Peer) (i : Nat) : Event :=
  .aux (.write (.report a r) (p.t.visit a r (i/2)).doneAt)
def packed (a : Fin 2) (i : Nat) (c : Col) := Event.aux (Fused.Plan.packedAt a i c)
def fromInput (a : Fin 2) (i : Nat) (c : Col) : Event :=
  .aux (.read (.input a c) i (p.t.host a i) (p.lane a i c))
def through (i : Nat) (c : Col) : Event := .aux (.read (.stage c) i (p.t.host 0 i+8) 0)

def Origin (P : Program Event Addr Nat) (X : Execution Event Nat) (a : Fin 2) (i : Nat) (c : Col) :=
  let dest := Event.aux (.write (.wire a c) i)
  P.access dest = .write ∧ X.cause dest (.aux (.write (.pub a) (i/2))) ∧
  P.writeValue dest = P.writeValue (packed a i c) ∧
  (a = 0 → P.access (p.through i c) = .read ∧ Exact P X (p.through i c) (packed a i c) ∧
    X.cause (packed a i c) (p.through i c) ∧ X.cause (p.through i c) dest) ∧
  (c.val < 384 ∨ 386 ≤ c.val ∧ c.val < 394 →
    P.access (p.fromInput a i c) = .read ∧
    Exact P X (p.fromInput a i c) (.aux (.write (.input a c) i)) ∧
    X.cause (p.fromInput a i c) (packed a i c) ∧
    P.writeValue dest = (if 386 ≤ c.val ∧ c.val < 390 then
      X.readValue (p.fromInput a i c)%4294967296 else X.readValue (p.fromInput a i c)))

def Issuance (P : Program Event Addr Nat) (X : Execution Event Nat)
    (a : Fin 2) (r : Peer) (i : Nat) :=
  let k := i/2
  let v := p.t.visit a r k
  let u := Event.aux (p.t.peek a r i)
  let back := Event.aux (p.t.scanAt a r k)
  P.access u = .read ∧ Exact P X u (.aux (.write (.pub a) v.offer)) ∧
  X.readValue u = 2*v.offer+2 ∧ i < X.readValue u ∧
  P.access (p.returned a r i) = .write ∧ P.access back = .read ∧
  (if v.sampled = 0 then
    Exact P X back (.aux (.write (.retired r) 0)) ∧ X.cause (p.returned a r i) (.aux (.write (.retired r) 0))
   else Exact P X back (.aux (.write (.report a r) (v.sampled-1))) ∧
    X.readValue back = 2*v.sampled ∧ i < X.readValue back) ∧
  X.cause (p.returned a r i) back ∧ X.cause back (.aux (.write (.back a) k)) ∧
  ∀ m, let z := p.flag a r i m
    P.access z = .read ∧ Exact P X z (.aux (.write (.wire a (Use.header 0 m).col) i)) ∧
    X.readValue z = (if m.val=0 then a.val else mask a i) ∧
    X.cause (.aux (.write (.pub a) k)) u ∧ X.cause u z ∧ X.cause z (p.returned a r i)

def Funded (P : Program Event Addr Nat) (X : Execution Event Nat)
    (a : Fin 2) (r : Peer) (i j : Nat) :=
  let k := j/2-2
  let ask := Event.aux (p.t.admitAt a j)
  let head := Event.aux (.write (.back a) k)
  let scan := Event.aux (p.t.scanAt a r (i/2))
  P.access ask = .read ∧ Exact P X ask head ∧ X.readValue ask = 2*(j/2)-2 ∧
  i < X.readValue ask ∧ X.cause scan head ∧ X.cause head ask ∧
  ∀ c, X.cause ask (packed a j c) ∧ X.cause ask (.aux (.write (.wire a c) j))

end Map
open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h
variable {f : Nat → Nat} (sel : p.s.Picks f)
include sel

variable (old : Body)

omit h sel in
theorem exactAt {f : Nat → Nat} {b i u l} (z : p.Issued b i u l) :
    (p.program old).access (.aux (.read b i u l)) = .read ∧
    Exact (p.program old) (p.run old f) (.aux (.read b i u l)) (.aux (.write b i)) :=
  ⟨p.typed z,rfl,rfl⟩

omit sel in
theorem origin (f : Nat → Nat) (a : Fin 2) (i : Nat) (hi : i < 64) (c : Col) :
    p.Origin (p.program old) (p.run old f) a i c := by
  have lo := (h.before a 0 hi).1
  refine ⟨p.write (b:=.wire a c) (i:=i) hi,show p.t.host a i+13 < p.t.tail a (i/2) by omega,?_,?_,?_⟩
  · unfold packed Fused.Plan.packedAt
    split
    · subst a;rfl
    · rfl
  · intro same;subst a
    have t := exactAt (f:=f) (p:=p) old (.stage i c hi)
    refine ⟨t.1,t.2,?_,?_⟩
    · exact Nat.add_lt_add_left (by decide : 3 < 8) _
    · exact Nat.add_lt_add_left (by decide : 8 < 13) _
  intro range
  have t := exactAt (f:=f) (p:=p) old (.input a i c hi range)
  refine ⟨t.1,t.2,?_,?_⟩
  · unfold packed Fused.Plan.packedAt
    split
    · subst a;exact Nat.lt_add_of_pos_right (by decide : 0 < 3)
    · exact Nat.lt_add_of_pos_right (by decide : 0 < 13)
  · change p.valueAt a i c = if 386 ≤ c.val ∧ c.val < 390 then p.raw a i c%4294967296 else p.raw a i c
    unfold raw
    split
    · rename_i test
      have idx : (c.val-386)%4 = c.val-386 := by omega
      simp [valueAt,idx,show c.val ≠ 0 by omega,show ¬c.val < 384 by omega,
        show c.val ≠ 384 by omega,show c.val ≠ 385 by omega,test.2]
    · rfl

omit sel in
theorem funded (f : Nat → Nat) (a : Fin 2) (r : Peer) {i j}
    (lt : i < j) (eq : i%4=j%4) (hj : j < 64) :
    p.Funded (p.program old) (p.run old f) a r i j := by
  have x := h.reuse a r lt eq hj
  have t := exactAt (f:=f) (p:=p) old (.permit a j (by omega) hj)
  refine ⟨t.1,t.2,show 2*(j/2-2)+2=2*(j/2)-2 by omega,show i<2*(j/2-2)+2 by omega,?_,
    show p.t.head a (j/2-2) < p.t.host a j-5 by omega,?_⟩
  · dsimp only [Fused.Plan.scanAt];split <;> exact x.1
  intro c
  refine ⟨?_,show p.t.host a j-5 < p.t.host a j+13 by omega⟩
  unfold packed Fused.Plan.packedAt
  split
  · subst a;change p.t.host 0 j-5 < p.t.host 0 j+3;omega
  · change p.t.host a j-5 < p.t.host a j+13;omega

end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
