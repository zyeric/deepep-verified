import FusionWindow
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Plan
-- Control points carry a role id and timestamp. Different warp
-- classes get disjoint roles, including the two asynchronous groups.
def beginAt (t : Plan) (rx : Bool) (j : Nat) :=
  if rx then t.r j else t.f j
def ownerId (rx : Bool) := if rx then 480 else 224
def stepAt (t : Plan) (rx : Bool) (j offset : Nat) :=
  Ev.cut (t.beginAt rx j + offset) (ownerId rx)

inductive Local (t : Plan) : Ev → Ev → Prop where
  | again (i j) : i < j → j < 128 → Local t (t.stepAt false i 40) (t.stepAt false j 8)
  | post (j) : Local t (t.stepAt false j 80) (t.stepAt false j 85)
  | exportTail (j) : j < 128 → Local t (t.stepAt false j 85) (.write .tail (j/2))
  | credit (j) : 4 ≤ j → j < 128 → Local t
      (.read .head (t.grant j/2-1) (t.permit j) 0) (t.stepAt false j 43)
  | emit (j) : Local t (t.stepAt false j 43) (t.stepAt false j 45)
  | gate (j) : j < 128 → Local t (.read .tail (t.ends (j/2)) (t.seen j) 0) (t.stepAt true j 1)
  | proxy (j) : j < 128 → Local t (.read .tail (t.ends (j/2)) (t.seen j) 0) (t.stepAt true j 5)
  | start (j) : Local t (t.stepAt true j 5) (t.stepAt true j 8)
  | complete (j) : Local t (t.stepAt true j 40) (t.stepAt true j 50)
  | joined (j) : Local t (t.stepAt true j 80) (t.stepAt true j 85)
  | first (j) (v : Use) : (∀ w, v ≠ .x w) → Local t (t.stepAt true j 1) (.read (.slot v.col) j (t.r j+lag v) v.lane.val)
  | last (j) (v : Use) : (∀ w, v ≠ .x w) → Local t (.read (.slot v.col) j (t.r j+lag v) v.lane.val) (t.stepAt true j 85)
  | commit (rx j) : Local t (t.stepAt rx j 45) (t.stepAt rx j 50)
  | drain (rx j) : Local t (t.stepAt rx j 50) (t.stepAt rx j 80)
  | resume (rx j) : Local t (t.stepAt rx j 40) (t.stepAt rx j 45)
  | reuse (rx i j) : i < j → j < 128 → Local t (t.stepAt rx i 80) (t.stepAt rx j 8)
  | publish (j) : j < 128 → Local t (t.stepAt false j 80) (.write .tail (j/2))
  | sender (s i j) : i < j → j < 32 → Local t (.write (.pub s) i) (.write (.pub s) j)
  | ordered (i j) : i < j → j < 64 → Local t (.write .tail i) (.write .tail j)
  | reserve (j) : 4 ≤ j → j < 128 → Local t
      (.read .head (t.grant j/2-1) (t.permit j) 0) (t.stepAt false j 45)
  | release (j k) : j/2 ≤ k → k < 64 → t.paid k →
      Local t (t.stepAt true j 85) (.write .head k)
  | submit (j k) : j/2 ≤ k → k < 64 → t.paid k →
      Local t (.read .tail (t.ends (j/2)) (t.seen j) 0) (.write .head k)
  | admit (j) : 4 ≤ j → j < 128 → Local t
      (.read .head (t.grant j/2-1) (t.permit j) 0) (.write .tail (j/2))
  | submitted (j) : j < 128 → Local t (t.stepAt true j 50)
      (.read (.slot (Use.idx 0).col) j (t.r j+55) 0)
  | field (j k) : j < 128 → Local t (.write (.result (.id k)) j) (.write (.result (.wt k)) j)
  | user (j k) : j < 128 → Local t (.cut 2000001 1024) (.read (.result k) j 2000002 0)

-- Inputs on the old run used a marker but not a full word probe.
-- The same deterministic extension serves as one possible completion.
def payload (s : Fin 2) (q : Nat) (c : Col) :=
  let v := src s q ⟨(c.val-386)%4,by omega⟩
  if c.val = 0 then 0x3f001080+1024*s.val+q
  else if c.val < 384 then 0x40000000+1048576*s.val+512*q+c.val
  else if c.val = 384 then s.val else if c.val = 385 then 128
  else if c.val < 390 then v.1%4294967296
  else if c.val < 394 then v.2 else 0

def raw (s : Fin 2) (q : Nat) (c : Col) :=
  if 386 ≤ c.val ∧ c.val < 390 then (src s q ⟨(c.val-386)%4,by omega⟩).1
  else payload s q c

variable (t : Plan)
def dataAt (j : Nat) := payload (t.owner j) (t.q j)
def pair (j : Nat) (k : Fin 4) :=
  transform (t.dataAt j (Use.idx k).col) (t.dataAt j (Use.wt k).col)

def bits : Bank → Nat → Nat
  | .input s c,i => raw s i c
  | .stage c,i => payload 0 i c
  | .wire s c,i => payload s i c
  | .fwd c,j | .slot c,j => t.dataAt j c
  | .sink w,j | .result (.x w),j => t.dataAt j (Use.x w).col
  | .result (.id k),j => (t.pair j k).1
  | .result (.wt k),j => (t.pair j k).2
  | .retired _,_ => 1
  | _,k => 2*k+2

def sync : Bank → Prop
  | .pub _ | .back _ | .retired _ | .report .. | .head | .tail => True
  | _ => False

def value (slots : List Nat) : Ev → Nat
  | .write b i => t.bits b i
  | .prior s c => (slots[396*s+c.val]?).getD 0
  | _ => 0

noncomputable def program (slots : List Nat) : Program Ev (Bank × Nat) Nat where
  access := t.access
  address := loc
  writeValue := t.value slots
  programOrder := Local t
  initializes
    | .prior .. => True
    | _ => False
  release
    | .write .head k => k < 63
    | .write b _ => sync b
    | _ => False
  acquire
    | .read b .. => sync b
    | _ => False
  scopeCompatible _ _ := True

noncomputable def run (slots : List Nat) : Execution Ev Nat where
  readsFrom := rf
  readValue u := t.value slots (rf u)
  cause u v := t.stamp u < t.stamp v
  coherence u v := t.access u = .write ∧ t.access v = .write ∧ loc u = loc v ∧ t.stamp u < t.stamp v

theorem written {w : Ev} (h : t.access w = .write) :
    (∃ s c, w = .prior s c ∧ s < 4) ∨
    ∃ b i, w = .write b i ∧ t.enabled b i := by
  cases w <;> simp [access] at * <;> (try split at h) <;> (try simp_all)
  exact ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem read {u : Ev} (h : t.access u = .read) :
    ∃ b i atTick l, u = .read b i atTick l ∧ Issued t b i atTick l := by
  cases u <;> simp [access] at * <;> (try split at h) <;> (try simp_all)
  exact ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,h⟩

theorem typed {b i u l} (h : Issued t b i u l) :
    t.access (.read b i u l) = .read := by simp [access,h]

theorem write {b i} (h : t.enabled b i) : t.access (.write b i) = .write := by
  simp [access,h]

end Plan
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
