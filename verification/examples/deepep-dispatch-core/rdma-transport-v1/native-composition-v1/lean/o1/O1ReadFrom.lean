import O1Fields

/-! Supplied event identities on one receiver.  The external program may contain
arbitrary extra writes.  A tag associates an event with its logical operation,
without assigning a GPU timestamp to that event.  In particular fetch is a
separate observer of a dense row. -/
namespace Q1.Progress.Output.Bridge.Readback
open CommVerify.DeepEP.Normal
open CommVerify.EventGraph

variable {B : Launch} {v : Pair.Trace B} {d : D} {a : Safe.Plan}
  {r : R} {n l f : Nat} {e : Item}

def Window (v : Pair.Trace B) (d : D) (r : R) (n : Nat) (e : Item) (l f : Nat) :=
  f < n ∧ ∃ b k p, Path (v.channel e.point.channel) d r e.source e.ticket
    e.point.index b e.clock k p l f

theorem windowOf (cold : v.state 0 = Pair.initial B) (x : Actual v d r n e) :
    ∃ l f, Window v d r n e l f ∧
      ∀ l' f', Window v d r n e l' f' → l' = l ∧ f' = f := by
  obtain ⟨b,k,p,l,f,fn,h⟩ := x.lifetime cold
  refine ⟨l,f,⟨fn,b,k,p,h⟩,?_⟩
  rintro _ _ ⟨_,_,_,_,g⟩
  exact (g.unique h).2.2.2.2.2.2

inductive Tap where
  | slot (u : Use)
  | tile (w : XWord)
  | output (g : F)

inductive Tag where
  | put (p : Point) (copy : Nat) (g : F)
  | load (p : Point) (request finish : Nat) (u : Use)
  | fill (p : Point) (request finish : Nat) (w : XWord)
  | pull (p : Point) (request finish : Nat) (w : XWord)
  | emit (p : Point) (request finish row : Nat) (g : F)
  | fetch (row : Nat) (g : F)

variable {q : Q} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}

def Tap.reader (t : Tap) (i : q.I) : Q.Ev q := match t with
  | .slot u => .load i u
  | .tile w => .pull i w
  | .output g => .fetch i g

def Tap.writer (t : Tap) (i : q.I) : Q.Ev q := match t with
  | .slot u => .put i u.field
  | .tile w => .fill i w
  | .output g => .emit i g

def Tap.readTag (t : Tap) (p : Point) (l f row : Nat) : Tag := match t with
  | .slot u => .load p l f u
  | .tile w => .pull p l f w
  | .output g => .fetch row g

def Tap.writeTag (t : Tap) (e : Item) (l f row : Nat) : Tag := match t with
  | .slot u => .put e.point e.clock u.field
  | .tile w => .fill e.point l f w
  | .output g => .emit e.point l f row g

structure Marked (P : Program E A Nat) (tag : E → Option Tag)
    (e : Item) (l f row : Nat) (t : Tap) (read write : E) : Prop where
  typed : P.access read = .read
  reader : tag read = some (t.readTag e.point l f row)
  writer : tag write = some (t.writeTag e l f row)

/-- Only write semantics are supplied.  The staging and output computations
use the external reads of this very item, including all index/weight inputs. -/
structure Stores (P : Program E A Nat) (X : Execution E Nat) (m : Q.Ev q → E)
    (input : CommVerify.DeepEP.Normal.Input) (i : q.I) : Prop where
  put : ∀ g, P.writeValue (m (.put i g)) = Q.wire input q i g
  fill : ∀ w, P.writeValue (m (.fill i w)) = X.readValue (m (.load i (.x w)))
  emit : ∀ g, P.writeValue (m (.emit i g)) = Q.compute input
    (fun u => X.readValue (m (.load i u))) (fun w => X.readValue (m (.pull i w))) g

/-- A local RF commuting square on the given observation and graph. -/
def Lift (X : Execution E Nat) (m : Q.Ev q → E) (g : q.Ex) (i : q.I) (t : Tap) :=
  X.readsFrom (m (t.reader i)) = m (g.readsFrom (t.reader i))

theorem fromOrder {read write : E} (ok : Consistent P X)
    (typed : P.access read = .read) (ordered : X.cause write read)
    (cover : ∀ w, P.access w = .write → P.address w = P.address read →
      w = write ∨ X.coherence w write ∨ X.cause read w) :
    X.readsFrom read = write :=
  ok.readsFromUnique typed ordered cover

theorem sameWriter {z : Safe.Execution a} {j : a.Event r} (h : Fields B d e a r z j)
    (t : Tap) : ((z.run j.1).e r).readsFrom (t.reader j.2) = t.writer j.2 := by
  cases t with
  | slot u => exact h.load u
  | tile w => exact h.tile w
  | output g => exact (h.fetch g).1

theorem liftOfOrder {z : Safe.Execution a} {j : a.Event r} (h : Fields B d e a r z j)
    (ok : Consistent P X) (m : Q.Ev (a.q j.1 r) → E) (t : Tap)
    (typed : P.access (m (t.reader j.2)) = .read)
    (ordered : X.cause (m (t.writer j.2)) (m (t.reader j.2)))
    (cover : ∀ w, P.access w = .write → P.address w = P.address (m (t.reader j.2)) →
      w = m (t.writer j.2) ∨ X.coherence w (m (t.writer j.2)) ∨ X.cause (m (t.reader j.2)) w) :
    Lift X m ((z.run j.1).e r) j.2 t := by
  rw [Lift,sameWriter h t]
  exact fromOrder ok typed ordered cover

theorem values {input : CommVerify.DeepEP.Normal.Input} {h : q.Valid} {u : q.Values}
    {g : q.Ex} {m : Q.Ev q → E} {i : q.I} (run : Q.Run input h u g)
    (ok : Consistent P X) (store : Stores P X m input i)
    (typed : ∀ t : Tap, P.access (m (t.reader i)) = .read)
    (writer : ∀ t : Tap, g.readsFrom (t.reader i) = t.writer i)
    (rf : ∀ t, Lift X m g i t) :
    ∀ t : Tap, X.readValue (m (t.reader i)) = g.readValue (t.reader i) := by
  have raw (t : Tap) : X.readValue (m (t.reader i)) = P.writeValue (m (t.writer i)) := by
    rw [ok.valueAgreement (typed t),show X.readsFrom (m (t.reader i)) = _ from rf t,writer t]
  have graph (t : Tap) :
      g.readValue (t.reader i) = (Q.program input u).writeValue (t.writer i) := by
    have read : (Q.program input u).access (t.reader i) = .read := by cases t <;> rfl
    rw [run.ok.valueAgreement read,writer t]
  have slot (b : Use) : X.readValue (m (.load i b)) = g.readValue (.load i b) :=
    (raw (.slot b)).trans ((store.put b.field).trans (graph (.slot b)).symm)
  have tile (w : XWord) : X.readValue (m (.pull i w)) = g.readValue (.pull i w) :=
    (raw (.tile w)).trans ((store.fill w).trans ((slot (.x w)).trans
      ((run.staged i w).symm.trans (graph (.tile w)).symm)))
  intro t
  cases t with
  | slot b => exact slot b
  | tile w => exact tile w
  | output b =>
    refine (raw (.output b)).trans ((store.emit b).trans ?_)
    rw [funext slot,funext tile,← run.result i]
    exact (graph (.output b)).symm

def index (h : Aligned v n d a r) (x : Actual v d r n e) : (a.q e.point.channel r).I :=
  ⟨e.point.index,Nat.lt_of_lt_of_eq x.consumed (h.bound e.point.channel)⟩

/-- The observer, image of every relevant event, Joint, trace and request
are fixed before the conclusion. No value equality of reads is assumed. -/
theorem observed (h : Aligned v n d a r) (x : Actual v d r n e)
    (window : Window v d r n e l f) (z : Safe.Execution a)
    (ok : Consistent P X) (m : Q.Ev (a.q e.point.channel r) → E) (tag : E → Option Tag)
    (labels : ∀ t : Tap, Marked P tag e l f (e.row B d r) t
      (m (t.reader (index h x))) (m (t.writer (index h x))))
    (store : Stores P X m ((a.packed e.point.channel).input r) (index h x))
    (rf : ∀ t, Lift X m ((z.run e.point.channel).e r) (index h x) t) :
    let i := index h x
    let u := v.channel e.point.channel
    let g := (z.run e.point.channel).e r
    u.event d r e.clock = some (.copyToNvl e.source e.ticket (e.point.index%4)) ∧
    Start u d r l (taken u d r (f+1)) ∧ u.site f = .finishRead d r ∧
    (∀ t : Tap, tag (m (t.reader i)) = some (t.readTag e.point l f (e.row B d r)) ∧
      X.readsFrom (m (t.reader i)) = m (t.writer i) ∧
      tag (X.readsFrom (m (t.reader i))) = some (t.writeTag e l f (e.row B d r)) ∧
      X.readValue (m (t.reader i)) = g.readValue (t.reader i)) ∧
    ∀ b, X.readValue (m (.fetch i b)) = Q.spec (a.input r) (e.key B).1 (e.key B).2 b := by
  obtain ⟨_,_,_,_,route⟩ := window
  have field := fieldsOf z (h.matchAt x (index h x) rfl)
  let c := e.point.channel
  have run := (Q.Tma.Edges.localRun
    (((z.run c).flow.reduce (a.valid c) r _ _).mp ((z.run c).ready r))).run
      ((a.valid c).route r).sample.2.2
  have eq := values run ok store (fun t => (labels t).typed) (sameWriter field) rf
  refine ⟨x.action.event,route.receive,route.finishSite,?_,fun b =>
    (eq (.output b)).trans (field.fetch b).2⟩
  intro t
  have src := (show X.readsFrom (m (t.reader (index h x))) = _ from rf t).trans
    (congrArg m (sameWriter field t))
  exact ⟨(labels t).reader,src,(congrArg tag src).trans (labels t).writer,eq t⟩

#assert_proof_axioms windowOf
#assert_proof_axioms liftOfOrder
#assert_proof_axioms values
#assert_proof_axioms observed
#print axioms observed
end Q1.Progress.Output.Bridge.Readback
