import SparseReports
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map
variable (p : Map)

-- The inherited bank set also contains the dense NVL ring. It is
-- disabled here. Repeat.Op alone owns the sparse ring. In the
-- disjoint auxiliary space .slot denotes the two output meta words.
def enabled : Bank → Nat → Prop
  | .fwd _, i | .sink _, i | .result _, i => i < 26
  | .slot c,i => i < 26 ∧ (∃ m : Fin 2, c = (Use.header 0 m).col)
  | .tail,_ | .head,_ => False
  | b,i => p.t.enabled b i

def index (b : Bank) (i : Nat) :=
  match b with
  | .result _ | .slot _ => p.dst i
  | _ => Fused.cell b i

def loc : Ev → Bank × Nat
  | .write b i | .read b i .. => (b,p.index b i)
  | e => Fused.loc e

def finalAt : Sink.Key → Nat
  | .x _ => 560
  | .id _ => 510
  | .wt _ => 520

def tick : Bank → Nat → Nat
  | .fwd _, j => p.beginAt false j+150
  | .sink _, j => p.beginAt true j+150
  | .slot _, j => p.beginAt true j+505
  | .result k, j => p.beginAt true j+finalAt k
  | b,i => p.t.tick b i

def stamp : Ev → Nat
  | .write b i => p.tick b i
  | .read _ _ u _ | .cut u _ => u
  | _ => 0

def lane (a : Fin 2) (i : Nat) (c : Col) :=
  if c.val < 384 then c.val/4%32 else 4*p.sender a i+(c.val-386)%4

-- If the sparse scan already copied a ticket, the remaining misses
-- are inspected after its full wait. A hit has no preceding hit in
-- the same scan (stride five, at most four checks).
def inspectAt (a : Fin 2) (r : Peer) (i : Nat) :=
  let v := p.t.visit a r (i/2)
  if r = 0 then v.work + i+1 + (if chosen a i then 100 else
    if (List.range i).any (fun l => decide (chosen a l ∧
      (p.t.visit a 0 (l/2)).work = v.work)) then 1100 else 0)
  else p.t.inspectTime a r i

inductive Issued (p : Map) : Bank → Nat → Nat → Nat → Prop where
  | input (s i) (c : Col) : i < 64 → (c.val < 384 ∨ 386 ≤ c.val ∧ c.val < 394) →
    Issued p (.input s c) i (p.t.host s i) (p.lane s i c)
  | stage (i c) : i < 64 → Issued p (.stage c) i (p.t.host 0 i+8) 0
  | inspect (s r i) (m : Fin 2) : i < 64 →
    Issued p (.wire s (Use.header 0 m).col) i (p.inspectAt s r i) r.val
  | fetch (j c) : j < 26 →
    Issued p (.wire (p.src j) c) (p.q j) (p.beginAt false j+100) 0
  | take (part : Part) (j) : j < 26 →
    Issued p part.shared j (p.beginAt part.rx j+410) 0
  | metadata (j) (m : Fin 2) : j < 26 → Issued p (.slot (Use.header 0 m).col) j 100000002 0
  | final (j k) : j < 26 → Issued p (.result k) j 100000002 0
  | permit (s i) : 4 ≤ i → i < 64 → Issued p (.back s) (i/2-2) (p.t.host s i-5) (i%7)
  | visible (s a k) : k < 32 →
    Issued p (.pub s) (p.t.visit s a k).offer (p.t.visit s a k).observe a.val
  | report (s a k) : k < 32 → (p.t.visit s a k).sampled ≠ 0 →
    Issued p (.report s a) ((p.t.visit s a k).sampled-1) (p.t.visit s a k).scan s.val
  | retired (s a k) : k < 32 → (p.t.visit s a k).sampled = 0 →
    Issued p (.retired a) 0 (p.t.visit s a k).scan s.val

noncomputable def access : Ev → Access := by
  classical
  exact fun
    | .write b i => if p.enabled b i then .write else .other
    | .read b i t a => if Issued p b i t a then .read else .other
    | _ => .other

def window (b : Bank) (i u : Nat) :=
  p.enabled b i ∧ p.tick b i < u ∧
    ∀ j, i < j → p.enabled b j → p.index b i = p.index b j → u < p.tick b j

theorem typed {b i t a} (u : p.Issued b i t a) : p.access (.read b i t a) = .read := by
  simp [access,u]
theorem write {b i} (u : p.enabled b i) : p.access (.write b i) = .write := by
  simp [access,u]

theorem written {e} (w : p.access e = .write) :
    ∃ b i, e = .write b i ∧ p.enabled b i := by
  cases e <;> simp [access] at *
  · exact ⟨_,_,⟨rfl,rfl⟩,w⟩
  · split at w <;> contradiction

theorem read {e} (u : p.access e = .read) :
    ∃ b i t a, e = .read b i t a ∧ p.Issued b i t a := by
  cases e <;> simp [access] at *
  · split at u <;> contradiction
  · exact ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,u⟩
end Map
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
