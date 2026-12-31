import CommVerify.Transition
import CommVerify.Readers
import CommVerify.CellReadback
import CommVerify.ProxySnapshot

namespace CommVerify.RingProtocol

/-- One queue, one epoch. Both cursors are exclusive, unbounded ordinals. -/
structure Cursor where
  head : Nat
  tail : Nat

def Cursor.live (s : Cursor) (i : Nat) := s.head ≤ i ∧ i < s.tail

def Cursor.valid (s : Cursor) (cap : Nat) := s.head ≤ s.tail ∧ s.tail ≤ s.head + cap

inductive Step (cap : Nat) : Cursor → Cursor → Prop
  | publish {h t} (room : t < h + cap) : Step cap ⟨h,t⟩ ⟨h,t+1⟩
  | reclaim {h t k} (advance : h ≤ k) (ready : k ≤ t) : Step cap ⟨h,t⟩ ⟨k,t⟩

variable {cap next seen : Nat} {s t : Cursor}

theorem Step.preserve (step : Step cap s t) (inv : s.valid cap) : t.valid cap := by
  cases step <;> simp [Cursor.valid] at * <;> omega

theorem invariant (run : Reachable (Step cap) ⟨0,0⟩ s) : s.valid cap :=
  run.invariant (by simp [Cursor.valid]) (fun step => step.preserve)

theorem Cursor.unique (inv : s.valid cap) {i j : Nat} (a : s.live i) (b : s.live j)
    (alias : i % cap = j % cap) : i = j := by
  unfold Cursor.live at a b
  unfold Cursor.valid at inv
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := Readers.previousAtSlot_lt_credit (observed := s.head) lt alias (by omega)
    omega
  · exact eq
  · have := Readers.previousAtSlot_lt_credit (observed := s.head) gt alias.symm (by omega)
    omega

/-- A conservative local cut for one write. A sample beyond the projected
ticket is clipped. No monotonicity across independently sampled cuts is assumed. -/
def before (next seen : Nat) : Cursor := ⟨min seen next,next⟩
def after (next seen : Nat) : Cursor := ⟨min seen next,next+1⟩

/-- The observed prefix has a protocol-specific explanation for *all*
earlier uses. In particular this field does not mention aliasing. -/
structure Grant (cap next seen : Nat) (finished : Nat → Prop) : Prop where
  room : next - seen < cap
  release : ∀ i, i < next → i < seen → finished i

variable {finished : Nat → Prop}

theorem Grant.publish (g : Grant cap next seen finished) :
    Step cap (before next seen) (after next seen) ∧ (after next seen).valid cap := by
  have h := g.room
  have step : Step cap (before next seen) (after next seen) := .publish (by omega)
  exact ⟨step, step.preserve (by simp [before,Cursor.valid]; omega)⟩

theorem Grant.retire (g : Grant cap next seen finished) {i : Nat}
    (lt : i < next) (alias : i % cap = next % cap) : i < seen ∧ finished i := by
  have live : (after next seen).live next := by simp [after,Cursor.live]; omega
  have past : i < seen := by
    apply Nat.lt_of_not_ge
    intro pending
    have eq := Cursor.unique g.publish.2 (i := i) (by simp [after,Cursor.live]; omega) live alias
    omega
  exact ⟨past,g.release i lt past⟩

open EventGraph
variable {E A V I : Type} {p : Program E A V} {e : Execution E V}

/-- A physical cell projection. A mandatory probe (possibly metadata) can
order writes even when there is no selected payload read. -/
structure Channel (p : Program E A V) (e : Execution E V) (cap : Nat)
    (rank : I → Nat) (active : I → Prop) (put : I → E) (uses : I → E → Prop) where
  index : ∀ i j, rank i = rank j → i = j
  credit : I → Nat
  grant : ∀ j, active j → Grant cap (rank j) (credit j)
    (fun n => ∀ i, rank i = n → active i → ∀ u, uses i u → e.cause u (put j))
  probe : ∀ i, active i → ∃ u, uses i u ∧ e.cause (put i) u
  typed : ∀ i, active i → p.access (put i) = .write ∧ ¬ p.initializes (put i)
  cover : ∀ j, active j → ∀ z, p.access z = .write → p.address z = p.address (put j) →
    p.initializes z ∨ ∃ i, active i ∧ rank i % cap = rank j % cap ∧ z = put i

variable {rank : I → Nat} {active : I → Prop} {put : I → E} {uses : I → E → Prop}
  (c : Channel p e cap rank active put uses) {i j : I} {u : E}

include c

theorem reuse (hi : active i) (hj : active j) (lt : rank i < rank j)
    (alias : rank i % cap = rank j % cap) (use : uses i u) : e.cause u (put j) :=
  ((c.grant j hj).retire lt alias).2 i rfl hi u use

theorem window (ok : Consistent p e) (hj : active j) (use : uses j u)
    (rd : p.access u = .read) (addr : p.address u = p.address (put j)) :
    CellReadback.Window p e put j u
      (fun a b => active a ∧ rank a % cap = rank b % cap) (fun a b => rank a < rank b) where
  read := rd
  write := (c.typed j hj).1
  live := (c.typed j hj).2
  address := addr
  cover := by simpa only [and_assoc] using c.cover j hj
  order := by
    intro a _
    rcases Nat.lt_trichotomy (rank a) (rank j) with h|h|h
    · exact .inr (.inl h)
    · exact .inl (c.index a j h)
    · exact .inr (.inr h)
  older := by
    intro a ha lt
    obtain ⟨v,actual,edge⟩ := c.probe a ha.1
    exact ok.causeTrans edge (reuse c ha.1 hj lt ha.2 actual)
  reuse := fun _ ha lt => reuse c hj ha.1 lt ha.2.symm use

theorem direct (ok : Consistent p e) (hj : active j) (use : uses j u)
    (rd : p.access u = .read) (addr : p.address u = p.address (put j))
    (ready : e.cause (put j) u) :
    e.readsFrom u = put j ∧ e.readValue u = p.writeValue (put j) :=
  CellReadback.currentAt ok (window c ok hj use rd addr) ready

theorem proxy (ok : Consistent p e) (hj : active j) (use : uses j u)
    (rd : p.access u = .read) (addr : p.address u = p.address (put j))
    {stamp : E → Nat} {lookup : ProxySnapshot.Lookup}
    (serial : ProxySnapshot.SerialAt e stamp u lookup) (valid : stamp (put j) ≤ lookup.validated) :
    e.readsFrom u = put j ∧ e.readValue u = p.writeValue (put j) := by
  apply ProxySnapshot.current ok rd (ProxySnapshot.excludeOlder serial valid)
  intro z wr same
  rcases (window c ok hj use rd addr).candidates ok z wr same with eq|old|future
  · exact .inl eq
  · exact .inr (.inl old)
  · exact .inr (.inr (ok.noFutureSource rd future))

end CommVerify.RingProtocol
