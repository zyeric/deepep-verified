import ECTime

/-! A single event universe for both destinations of a fixed pair history.
Ordinary events reuse the O1 labels and their physical-cell quotient.
Forwarder staging events and the receiver's own tile never alias here. -/
namespace EveningC.Reference
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open SerialCut

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}

inductive Phase
  | ready | fire | drain | publish | consume | finish

inductive Event (v : Pair.Trace B) (n : Nat)
  | old (d : D) (e : Ideal.Op v d n)
  | fill (d : D) (x : Row v d n) (f : F)
  | pull (d : D) (x : Row v d n) (f : F)
  | point (d : D) (x : Row v d n) (p : Phase)

inductive Addr
  | old (d : D) (z : Cell)
  | buffer (d c : D) (r : R) (f : F)
  | marker

noncomputable def access : Event v n → Access
  | .old _ e => Ideal.access e
  | .fill .. => .write
  | .pull .. => .read
  | .point .. => .other

def addr : Event v n → Addr
  | .old d e => .old d (Ideal.address e)
  | .fill d x f | .pull d x f => .buffer d x.item.point.channel x.r f
  | .point .. => .marker

def origin : Event v n → Event v n
  | .old d e => .old d (Ideal.rf e)
  | .pull d x f => .fill d x f
  | e => e

noncomputable def value (a : ∀ d, Bytes B d) : Event v n → Nat
  | .old d e => Ideal.word (a d) e
  | .fill d x f => (a d).wire x f
  | _ => 0

noncomputable def time (cold : v.state 0 = Pair.initial B) : Event v n → Time
  | .old d (.put z q) => putTime cold d n z q
  | .old _ (.get x t) => stop cold x t
  | .fill _ x _ => (2*(clock cold x).copy,1)
  | .point _ x .ready => (2*(clock cold x).copy,2)
  | .point _ x .fire => (2*(clock cold x).copy,3)
  | .pull _ x _ => (2*(clock cold x).copy,4)
  | .point _ x .drain => (2*(clock cold x).wait,0)
  | .point _ x .publish => (2*(clock cold x).publish,0)
  | .point _ x .consume => (2*(clock cold x).read,0)
  | .point _ x .finish => (2*(clock cold x).finish+1,0)

noncomputable def schedule (cold : v.state 0 = Pair.initial B) (n : Nat)
    (a : ∀ d, Bytes B d) : Schedule (Event v n) Addr :=
  ⟨access,addr,value a,time cold,origin⟩

abbrev mapping (v : Pair.Trace B) (d : D) (n : Nat) : Direct.Map v d n (Event v n) Addr :=
  ⟨.old d,fun z q => .old d (.put z q),fun x t => .old d (.get x t)⟩

def tag : Event v n → Option Group
  | .old .. => none
  | .fill _ x _ | .pull _ x _ | .point _ x _ => some (group x)

/-- Descriptors use symbolic record offsets. The optional record tag
is the issue ordinal. Values travel only via the separate field events. -/
def gear (v : Pair.Trace B) (d : D) (n : Nat) : Gear v d n (Event v n) Addr where
  addr := .buffer d
  fill := .fill d
  pull := .pull d
  ready x := .point d x .ready
  fire x := .point d x .fire
  drain x := .point d x .drain
  publish x := .point d x .publish
  consume x := .point d x .consume
  finish x := .point d x .finish
  tag := tag
  job x :=
    { copy := { owner := 0, ordinal := x.item.point.index, source := 0,
                destination := 1584*(x.item.point.index%4), bytes := 1584 }
      committed := true
      effects := .written (some x.item.point.index) }

theorem writeTime (cold : v.state 0 = Pair.initial B) (x : Row v d n) (t : Stage) :
    time cold ((mapping v d n).writer x t) = start cold x t :=
  put_clock cold x t

/-- Every active ordinary writer can be relabelled at the given stage.
In particular distinct mask lanes share the same word at the store. -/
theorem writers (a : Bytes B d) (x : Row v d n) (t : Stage) (z : Event v n)
    (wr : access z = .write) (eq : addr z = Addr.old d (cell x t)) :
    ∃ y, cell y t = cell x t ∧ z = (mapping v d n).writer y t := by
  cases z with
  | old d' e =>
    change Addr.old d' (Ideal.address e) = _ at eq
    obtain ⟨rfl,loc⟩ := Addr.old.inj eq
    rcases (Ideal.planes v n a t).cover x e wr loc with ini | ⟨y,same,rfl⟩
    · exact False.elim ini
    · exact ⟨y,same,rfl⟩
  | fill => contradiction
  | pull => contradiction
  | point => contradiction

theorem fillWriters (x : Row v d n) (f : F) (z : Event v n)
    (wr : access z = .write) (eq : addr z = (gear v d n).place x f) :
    ∃ y, Owner x y ∧ z = (gear v d n).fill y f := by
  cases z with
  | fill d' y g =>
    change Addr.buffer d' y.item.point.channel y.r g = Addr.buffer d x.item.point.channel x.r f at eq
    obtain ⟨rfl,ch,r,rfl⟩ := Addr.buffer.inj eq
    exact ⟨y,⟨ch.symm,r.symm⟩,rfl⟩
  | old => contradiction
  | pull => contradiction
  | point => contradiction

#assert_proof_axioms writers
#assert_proof_axioms fillWriters
end EveningC.Reference
