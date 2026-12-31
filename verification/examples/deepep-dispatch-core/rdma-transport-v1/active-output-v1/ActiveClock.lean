import ActiveSafety
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Four

-- One admissible ordering, not GPU timestamps. The first consumer
-- interval sees signal 1 and returns 4 directly. One successful poll
-- supplies tickets 4 through 7. Tail 6 has space for two more.
def first (j : Nat) := if j < 4 then 151+10*j else 100*(j/2)+51+10*(j%2)
def lag : Use → Nat
  | .header .. => 1
  | .x _ => 2
  | .idx _ => 5
  | .wt _ => 6

def time : E → Nat
  | .ack b => if b = 1 then 195 else 100*b+115
  | .read j v => first j + lag v
  | .wait j _ => first j + 7
  | .joinAt j => first j + 8
  | .tx j => first j + 4
  | .imported j => first j
  | z => stamp z

def source : E → E
  | .poll b => .ack (max 1 (b-2))
  | z => fromEvent z

def creditPoll (j : Nat) := if j/2 = 3 then 2 else j/2

inductive Local : E → E → Prop where
  | keep {u v} : PO u v → u ≠ .poll 3 → Local u v
  | admission (b : Nat) : Local (.poll (creditPoll (2*b))) (.signal b)
  | reserve (j : Nat) : Local (.poll (creditPoll j)) (.issue j)

def kind : E → Access
  | .ack 0 | .observe 0 | .poll 3 => .other
  | z => access z

def prog (x : Body) (entry : A → Nat) : Program E A Nat where
  access := kind
  address := addr
  writeValue
    | .put j c => x j c
    | .prior z => if z = head ∨ z = tailCell then 0 else entry z
    | .signal b | .ack b => stop b
    | _ => 0
  programOrder u v := Local u v ∧ time u < time v
  initializes
    | .prior _ => True
    | _ => False
  release
    | .signal _ => True
    | .ack b => b < 63
    | _ => False
  acquire
    | .observe _ | .poll _ => True
    | _ => False
  scopeCompatible _ _ := True

def exec (x : Body) (entry : A → Nat) : Execution E Nat where
  readsFrom := source
  readValue u := (prog x entry).writeValue (source u)
  cause u v := time u < time v
  coherence u v := kind u = .write ∧ kind v = .write ∧ addr u = addr v ∧ time u < time v

theorem bounds (v : Use) : 1 ≤ lag v ∧ lag v ≤ 6 := by cases v <;> decide +revert
theorem baseWr {w : E} (wr : kind w = .write) : access w = .write := by
  unfold kind at wr;split at wr <;> first | contradiction | assumption
theorem baseRd {w : E} (rd : kind w = .read) : access w = .read := by
  unfold kind at rd;split at rd <;> first | contradiction | assumption

theorem legal {u : E} (rd : kind u = .read) :
    kind (source u) = .write ∧ addr (source u) = addr u ∧ time (source u) < time u := by
  rcases reads (baseRd rd) with ⟨j,v,h,rfl⟩|⟨k,h,rfl⟩|⟨k,lo,h,rfl⟩
  · have := bounds v; simp [source,kind,access,fromEvent,time,stamp,addr,h,first];split <;> omega
  · simp [source,kind,access,fromEvent,time,stamp,addr,h]
  · have pos : max 1 (k-2) = (max 1 (k-2)-1)+1 := by omega
    simp only [source]
    rw [pos]
    simp [kind,addr,time,stamp,access] <;> split <;> omega

theorem inject {u v : E} (wu : kind u = .write) (wv : kind v = .write)
    (eq : addr u = addr v) (h : time u = time v) : u = v := by
  apply uniqueTime (baseWr wu) (baseWr wv) eq
  rcases writes (x:=fun _ _ => 0) (baseWr wu) with ⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    rcases writes (x:=fun _ _ => 0) (baseWr wv) with ⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    simp only [time,stamp] at h ⊢ <;> (repeat' split at h) <;> omega

theorem later {u w : E} (rd : kind u = .read) (wr : kind w = .write)
    (eq : addr (source u) = addr w) (gt : time (source u) < time w) : time u < time w := by
  rcases reads (baseRd rd) with ⟨j,v,h,rfl⟩|⟨k,h,rfl⟩|⟨k,lo,h,rfl⟩ <;>
    rcases writes (x:=fun _ _ => 0) (baseWr wr) with ⟨_,rfl⟩|⟨i,c,_,rfl⟩|⟨b,_,rfl⟩|⟨b,_,rfl⟩ <;>
    simp only [source,fromEvent,time,stamp] at gt ⊢ <;> try omega
  all_goals first
    | exact False.elim ((controls _ _).1 eq)
    | exact False.elim ((controls _ _).2 eq)
    | exact False.elim ((controls _ _).1 eq.symm)
    | exact False.elim ((controls _ _).2 eq.symm)
    | simp [addr,source,head,tailCell,fromEvent] at eq; done
    | have slot := ((same _ _ _ _).mp eq).1;have := bounds v;unfold first;split <;> omega
    | (repeat' split at gt) <;> (repeat' split) <;> omega

#assert_proof_axioms later
end Four
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
