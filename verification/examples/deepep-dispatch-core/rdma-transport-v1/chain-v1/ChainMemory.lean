import ChainTransport
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

open CommVerify.Transport CommVerify.ProxySnapshot
namespace Channel
variable (a : Channel) (s : D)
inductive Mem
  | old (address : Nat)
  | put (i : a.T s) (b : ByteIx)
  | take (r : Reader) (data : Bool) (i : a.T s) (b : ByteIx)

namespace Mem
variable {a} {s} (ch : D) (value : Nat → ByteIx → Nat) (init : Nat → Nat)
def address : a.Mem s → Nat
  | .old z => z
  | .put i b | .take _ _ i b => Walk.offset ch a.capacity s i + b.val
def number : a.Mem s → Nat
  | .put i _ => i.val+1
  | _ => 0
def kind : a.Mem s → Access
  | .take r data i b =>
    if data then
      if (get a.p s i).mask.testBit r.val then .read else .other
    else if 1536 ≤ b.val ∧ b.val < 1544 then .read else .other
  | _ => .write
def initial : a.Mem s → Prop
  | .old _ => True
  | _ => False
def bytes : a.Mem s → Nat
  | .old z => init z
  | .put i b => value i b
  | _ => 0
def fromWrite : a.Mem s → a.Mem s
  | .take _ _ i b => .put i b
  | x => x
def prog : Program (a.Mem s) Nat Nat :=
  ⟨kind,address ch,bytes value init,fun _ _ => False,fun _ => False,fun _ => False,
    fun _ _ => False,initial⟩
def ex : Execution (a.Mem s) Nat :=
  ⟨fromWrite,fun z => bytes value init (fromWrite z),
    fun x y => kind x = .write ∧ kind y = .write ∧ address ch x = address ch y ∧ number x < number y,
    fun _ _ => False⟩
def arrival : a.Mem s → Nat
  | .put i _ => (a.tx s i).posted
  | _ => 0

theorem nw (r : Reader) (d : Bool) (i : a.T s) (b : ByteIx) :
    kind (take r d i b) ≠ .write := by simp only [kind];split <;> split <;> decide

theorem consistent (h : a.Valid) :
    Consistent (prog (a:=a) (s:=s) ch value init) (ex ch value init) := by
  constructor
  · intro r hr;cases r <;> first | rfl | contradiction
  · intro r _;cases r <;> rfl
  · intros;rfl
  · exact fun e => e
  · exact fun _ e => e.elim
  · exact fun e _ => e
  · exact fun _ e => e
  · exact fun e => ⟨e.1,e.2.1,e.2.2.1⟩
  · exact fun p q => ⟨p.1,q.2.1,p.2.2.1.trans q.2.2.1,Nat.lt_trans p.2.2.2 q.2.2.2⟩
  · exact fun _ e => Nat.lt_irrefl _ e.2.2.2
  · intro u v wu wv eq ne
    rcases Nat.lt_trichotomy (number u) (number v) with lt|same|lt
    · exact .inl ⟨wu,wv,eq,lt⟩
    · exfalso;apply ne
      change address ch u = address ch v at eq
      cases u <;> cases v <;> simp [number,address,prog,nw] at same eq wu wv ⊢
      all_goals first | contradiction | skip
      all_goals first | exact eq | exact ⟨Fin.ext same,((Walk.aliases _ _ _ _ _ _ _ h.cap _ _).mp eq).2.2.2⟩
    · exact .inr ⟨wv,wu,eq.symm,lt⟩
  · exact fun _ _ _ e => e.elim
  · intro u v wu wv eq f g
    refine ⟨wu,wv,eq,?_⟩
    cases u <;> cases v <;> simp [prog,initial,nw,number] at f g wv ⊢
  · exact fun e => e.elim

def view (r : Reader) (data : Bool) (i : a.T s) (b : ByteIx) : Lookup :=
  let z := a.rx r s i
  ⟨(a.tx s (z.upper-1)).posted,z.inspect,
    if data then a.serial.serve r s i b else z.inspect,z.inspect,false⟩

def plane (h : a.Valid) (s : D) : a.Plane s (a.Mem s) where
  p := prog ch value init
  x := ex ch value init
  consistent := consistent ch value init h
  put := put
  take := take
  arrival := arrival
  view := view
  writer _ _ := ⟨rfl,fun e => e⟩
  complete := by
    intro i b z wr _
    cases z with
    | old z => exact .inl trivial
    | put j t => exact .inr ⟨j,t,rfl⟩
    | take _ _ _ _ => exact False.elim (nw _ _ _ _ wr)
  mono := by
    intro u v rel
    obtain ⟨_,_,_,lt⟩ := rel
    cases u <;> cases v <;> simp [number,arrival] at lt ⊢
    exact h.monotone _ _ _ (Nat.le_of_lt lt) (Fin.isLt _)
end Mem
end Channel
end CommVerify.DeepEP.Normal.Chain
