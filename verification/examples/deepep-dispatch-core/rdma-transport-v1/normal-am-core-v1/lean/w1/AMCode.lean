import AMPairs

/-! A common address vocabulary for the logical field projection and
the supplied row cells. Only reached output addresses are named.
No arithmetic byte layout is inferred from these symbolic cells. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F XWord)
open Direct (Stage cell)
open _root_.W2.Stream (Posting Place)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

inductive Key
  | rdma (d c : D) (s : S) (slot : Nat) (f : F)
  | buffer (d c : D) (r : R) (f : F)
  | nvl (d c : D) (r : R) (slot : Nat) (f : F)
  | tile (d c : D) (r : R) (w : XWord)
  | output (d : D) (r : R) (j : Nat) (f : F)

def Key.logical : Key → Place
  | .rdma d c s j f => .inl (d,.rdma c s j f)
  | .buffer d c r f => .inr (.inl ((d,c,r),f))
  | .nvl d c r j f => .inr (.inr (.inl ((d,c,r),j,f)))
  | .tile d c r w => .inr (.inr (.inr (.inl ((d,c,r),w))))
  | .output d r j f => .inr (.inr (.inr (.inr ((d,r,j),f))))

def Key.decode : Place → Option Key
  | .inl (d,.rdma c s j f) => some (.rdma d c s j f)
  | .inl _ => none
  | .inr (.inl ((d,c,r),f)) => some (.buffer d c r f)
  | .inr (.inr (.inl ((d,c,r),j,f))) => some (.nvl d c r j f)
  | .inr (.inr (.inr (.inl ((d,c,r),w)))) => some (.tile d c r w)
  | .inr (.inr (.inr (.inr ((d,r,j),f)))) => some (.output d r j f)

theorem Key.decodeLogical (x : Key) : decode x.logical = some x := by cases x <;> rfl

theorem Key.injective {x y : Key} : x.logical = y.logical ↔ x = y := by
  refine ⟨fun e => ?_,congrArg logical⟩
  exact Option.some.inj ((decodeLogical x).symm.trans ((congrArg decode e).trans (decodeLogical y)))

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {u : DLayout.SharedInput B}

def Key.provider (s : Source v n u) : Key → s.g.A
  | .rdma d c src j f => (s.m d).addr (.rdma c src j f)
  | .buffer d c r f => (s.w d).addr c r f
  | .nvl d c r j f => (s.m d).addr (.nvl c r j f)
  | .tile d c r w => (s.m d).addr (.tile c r w)
  | .output d r j f => (s.m d).addr (.output r j f)

def Key.reached (v : Pair.Trace B) (n : Nat) : Key → Prop
  | .output d r j _ => ∃ x : Direct.Row v d n, x.r = r ∧ x.item.row B d r = j
  | _ => True

def Separates (s : Source v n u) :=
  ∀ x y : Key, x.reached v n → y.reached v n → x.provider s = y.provider s → x = y

variable (a : Visit v d n)

def Visit.name : Stage → Key
  | .rdma f => .rdma d a.row.item.point.channel a.row.item.source (a.row.item.ticket % 4) f
  | .slot t => .nvl d a.row.item.point.channel a.row.r (a.row.item.point.index % 4) t.field
  | .tile w => .tile d a.row.item.point.channel a.row.r w
  | .output f => .output d a.row.r (a.row.item.row B d a.row.r) f

def Visit.privateName (f : F) : Key := .buffer d a.row.item.point.channel a.row.r f

theorem Visit.reached (t : Stage) : (a.name t).reached v n := by
  cases t with
  | output f => exact ⟨a.row,rfl,rfl⟩
  | _ => trivial

theorem Visit.plane (s : Source v n u) (t : Stage) :
    s.g.p.address ((s.m d).writer a.row t) = (a.name t).provider s := by
  rw [writeDevice]
  cases t <;> rfl

theorem Visit.localName (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (t : Stage) :
    (_root_.W2.Stream.trace u.bytes cold p).addr (a.writeAt p t) = (a.name t).logical := by
  cases t <;> rfl

theorem Visit.privatePlane (s : Source v n u) (f : F) :
    s.g.p.address (s.write d a.row f) = (a.privateName f).provider s :=
  (s.provider d).flight.buffer.toTile a.row f

theorem Visit.privateLocal (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (f : F) :
    (_root_.W2.Stream.trace u.bytes cold p).addr (_root_.W2.Stream.fill p a.issue f) =
      (a.privateName f).logical := rfl

theorem Separates.alias {s : Source v n u} (sep : Separates s) {x y : Key}
    (a : x.reached v n) (b : y.reached v n) :
    x.logical = y.logical ↔ x.provider s = y.provider s := by
  rw [Key.injective]
  exact ⟨fun e => congrArg (Key.provider s) e,sep x y a b⟩

#assert_proof_axioms Key.injective
#assert_proof_axioms Visit.reached
#assert_proof_axioms Visit.plane
#assert_proof_axioms Visit.localName
#assert_proof_axioms Visit.privatePlane
#assert_proof_axioms Visit.privateLocal
#assert_proof_axioms Separates.alias
#print axioms Separates.alias
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
