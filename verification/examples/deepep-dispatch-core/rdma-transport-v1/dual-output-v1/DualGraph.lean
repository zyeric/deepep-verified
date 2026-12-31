import DualRing
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

inductive Node where
  | base (u : Event)
  | dense (u : Op)
  | pull (j : Fin 128) (c : Col)

namespace Frame
variable (b : Frame)
def wire (j : Nat) (c : Col) : Event := .aux (.write (.wire (b.src j) c) (b.q j))
def pullAt (j : Nat) := b.p.inspectAt (b.src j) 7 (b.q j) + 2

noncomputable def program (x y : Body) : Program Node (Sum Addr Cell) Nat where
  access
    | .base u => b.p.kind u
    | .dense u => b.s.access u
    | .pull .. => .read
  address
    | .base u => .inl (b.p.addr u)
    | .dense u => .inr u.cell
    | .pull j c => .inl (b.p.addr (b.wire j c))
  writeValue
    | .base u => b.p.writtenAt x u
    | .dense u => b.s.value b.s.payload y u
    | .pull .. => 0
  programOrder u v := match u,v with
    | .base a,.base d => b.p.PO a d
    | .dense a,.dense d => b.s.PO a d
    | .pull j _,.base v => v = b.m.dense j
    | .base u,.pull j _ => u = b.p.flag (b.src j) 7 (b.q j) 1
    | _,_ => False
  release
    | .base u => (b.p.program x).release u
    | .dense u => (b.s.program b.s.payload y).release u
    | .pull .. => False
  acquire
    | .base u => (b.p.program x).acquire u
    | .dense u => (b.s.program b.s.payload y).acquire u
    | .pull .. => False
  scopeCompatible _ _ := True
  initializes
    | .base u => (b.p.program x).initializes u
    | .dense u => (b.s.program b.s.payload y).initializes u
    | .pull .. => False

def stamp (f : Nat → Nat) : Node → Nat
  | .base v => b.p.time f v
  | .dense v => b.time v
  | .pull j _ => b.pullAt j

noncomputable def run (x y : Body) (f : Nat → Nat) : Execution Node Nat where
  readsFrom
    | .base u => .base (b.p.rf f u)
    | .dense u => .dense (b.s.source b.seed u)
    | .pull j c => .base (b.wire j c)
  readValue
    | .base u => (b.p.run x f).readValue u
    | .dense u => (b.ring y).readValue u
    | .pull j c => b.p.writtenAt x (b.wire j c)
  cause u v := b.stamp f u < b.stamp f v
  coherence u v := match u,v with
    | .base a,.base d => (b.p.run x f).coherence a d
    | .dense a,.dense d => (b.ring y).coherence a d
    | _,_ => False

def left (X : Execution Node Nat) : Execution Event Nat where
  readsFrom u := match X.readsFrom (.base u) with | .base v => v | _ => u
  readValue u := X.readValue (.base u)
  cause u v := X.cause (.base u) (.base v)
  coherence u v := X.coherence (.base u) (.base v)

def right (X : Execution Node Nat) : Execution Op Nat where
  readsFrom u := match X.readsFrom (.dense u) with | .dense v => v | _ => u
  readValue u := X.readValue (.dense u)
  cause u v := X.cause (.dense u) (.dense v)
  coherence u v := X.coherence (.dense u) (.dense v)
end Frame

namespace Frame.Valid
variable {b : Frame} (h : b.Valid)
include h

theorem bound (j : Fin 128) : j.val < b.s.n := h.dims.1.symm ▸ j.isLt

theorem times (j : Fin 128) :
    let a := b.src j
    let i := b.q j
    let v := b.p.t.visit a 7 (i/2)
    i < 64 ∧ v.work < b.pullAt j ∧ b.pullAt j < b.issue j ∧
    b.write j + 5 < v.report ∧ v.report < 10000*b.s.post (b.s.own j) := by
  obtain ⟨lo,_,_,_,_,_,_,_,_,before,after,post,_⟩ := h.line (h.bound j)
  have lt := (h.sparse.inspect (b.src j) 7 lo).1
  unfold pullAt
  exact ⟨lo,by omega,by omega,after,post⟩

theorem guard (j : Fin 128) (c : Col) :
    b.p.window (.wire (b.src j) c) (b.q j) (b.pullAt j) := by
  obtain ⟨lo,t,u,v,_⟩ := h.times j
  unfold write at v
  exact h.sparse.wire _ 7 _ lo t (by omega)

theorem newer {x f j c v}
    (co : (b.p.run x f).coherence (b.wire j c) v) (hj : j < 128) :
    b.pullAt j < b.p.time f v := by
  obtain ⟨_,wr,eq,lt⟩ := co
  cases v with
  | nvl => cases eq
  | aux v =>
    obtain ⟨g,i,rfl,hi⟩ := b.p.written (e:=v) wr
    obtain ⟨rfl,cell⟩ := Prod.mk.inj (Sum.inr.inj eq)
    obtain ⟨before,_,next⟩ := h.guard ⟨j,hj⟩ c
    rcases Nat.lt_trichotomy (b.q j) i with l|rfl|g
    · exact next _ l hi cell
    · exact False.elim (Nat.lt_irrefl _ lt)
    exact False.elim (Nat.lt_asymm lt (h.sparse.newer _ hi before cell.symm g))
end Frame.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
