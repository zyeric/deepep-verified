import W2Stream

/-! Erase only proof-dependent indices. A ticket contains its actual
destination, reader, channel, j, source, q, token and copy tick. In
particular, erasure does not collapse repeated slot generations. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC.SerialCut (Time)
open CommVerify.EventGraph (Access)
variable {B : Launch} {v : Pair.Trace B}

abbrev Ticket := D × R × Item
abbrev Label :=
  Open.Joint.Index ⊕ ((Ticket × F) ⊕ (Ticket × F)) ⊕
    ((Ticket × F) ⊕ (Ticket × Use)) ⊕
    ((Ticket × XWord) ⊕ (Ticket × XWord)) ⊕ ((Ticket × F) ⊕ (Ticket × F))

def ticket (i : Issue v) : Ticket := (i.d,i.r,i.item)

def liftLabel {E Z : Type} (f : E → Ticket) (x : E × Z) := (f x.1,x.2)

def label (p : Posting v) : Event p → Label :=
  Sum.map id (Sum.map (Sum.map (liftLabel ticket) (liftLabel ticket))
    (Sum.map (Sum.map (liftLabel (fun i => ticket i.val)) (liftLabel (fun e => ticket e.issue)))
      (Sum.map (Sum.map (liftLabel (fun e => ticket e.issue)) (liftLabel (fun e => ticket e.issue)))
        (Sum.map (liftLabel (fun e => ticket e.issue)) (liftLabel (fun e => ticket e.issue))))))

def One {X Y : Type} (f : X → Y) := ∀ i j, f i = f j → i = j

theorem each {X Y A C : Type} {f : X → A} {g : Y → C} (a : One f) (b : One g) :
    One (Sum.map f g) := by
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (a x y (Sum.inl.inj eq))
  · contradiction
  · contradiction
  exact congrArg Sum.inr (b x y (Sum.inr.inj eq))

theorem liftOne {X Z : Type} {f : X → Ticket} (h : One f) : One (liftLabel (Z := Z) f) :=
  fun _ _ eq => Prod.ext (h _ _ (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

theorem uniqueLabel (p : Posting v) : One (label p) := by
  have i : One (ticket (v := v)) := by
    rintro ⟨d,r,x,_,_,_⟩ ⟨z,s,y,_,_,_⟩ eq
    obtain ⟨rfl,rfl,rfl⟩ := show d = z ∧ r = s ∧ x = y by simpa only [ticket,Prod.mk.injEq] using eq
    rfl
  have e : One (fun e : Ended v => ticket e.issue) := fun x y eq => x.key y (i _ _ eq)
  have j : One (fun j : p.Written => ticket j.val) := fun _ _ eq => Subtype.ext (i _ _ eq)
  exact each (fun _ _ h => h) (each (each (liftOne i) (liftOne i))
    (each (each (liftOne j) (liftOne e))
      (each (each (liftOne e) (liftOne e)) (each (liftOne e) (liftOne e)))))

structure Fact where
  name : Label
  access : Access
  addr : Place
  value : Nat
  time : Time
  source : Label

variable (a : ∀ d, Direct.Bytes B d) (cold : v.state 0 = Pair.initial B) (p : Posting v)
def factOf (p : Posting v) (s : EveningC.SerialCut.Schedule (Event p) Place) (i : Event p) :=
  Fact.mk (label p i) (s.access i) (s.addr i) (s.value i) (s.time i) (label p (s.fromWrite i))

noncomputable def fact (i : Event p) := factOf p (trace a cold p) i

def recorded (n : Nat) (f : Fact) :=
  ∃ i : Event p, byCut (trace a cold p) n i ∧ fact a cold p i = f

theorem uniqueFact : One (fact a cold p) :=
  fun i j e => uniqueLabel p i j (congrArg Fact.name e)

#assert_proof_axioms uniqueLabel
#assert_proof_axioms uniqueFact
end W2.Stream
