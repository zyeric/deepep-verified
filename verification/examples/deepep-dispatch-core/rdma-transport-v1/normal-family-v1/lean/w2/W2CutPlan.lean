import W2CutQuiet
import DProject

/-! Port.sheet uses choice. Uniqueness of the actual installation and
of each reader's sequence makes all of its effective fields independent
of the cut. This includes every mask-only visit, not just delivered rows. -/
namespace Q1.Progress.Output.Dispatch.W2Cut
open CommVerify.DeepEP.Normal
open Q1.Progress.Output.Evening
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

variable {B : Launch} {v : Pair.Trace B} {n m : Nat} {d c : D}

theorem packetEq {s : S} {j : Nat} (a : Port.Packet v c d s n j)
    (b : Port.Packet v c d s m j) :
    a.tx = b.tx ∧ ∀ r, a.rx r = b.rx r := by
  obtain ⟨token,pack,_,_,_,land⟩ := a.history.unique b.history
  constructor
  · unfold Port.Packet.tx
    rw [token,pack,land]
  intro r
  obtain ⟨_,_,inspect,_,report⟩ :=
    Native.Joint.uniqueSequence (a.reader r).actual.path (b.reader r).actual.path
  simp only [Port.Packet.rx,inspect,report]

/-- Equality for arbitrary choices of witnesses for the same RDMA slots. -/
theorem sheetEq (a : Port.Sheet v c d n) (b : Port.Sheet v c d m)
    {left right : R → Chain.Walk} (walk : left = right) :
    Port.channel a left = Port.channel b right := by
  have send : (Port.channel a left).send = (Port.channel b right).send := by
    funext s
    exact congrArg (fun f : Port.Index B c d s → Chain.Send => List.ofFn f)
      (funext fun i => (packetEq (a s i) (b s i)).1)
  have marks (r : R) : ((Port.channel a left).line r).marks =
      ((Port.channel b right).line r).marks := by
    funext s
    exact congrArg (fun f : Port.Index B c d s → Chain.Stamp => List.ofFn f)
      (funext fun i => (packetEq (a s i) (b s i)).2 r)
  have lines : (Port.channel a left).line = (Port.channel b right).line := by
    funext r
    change Chain.Line.mk (left r) ((Port.channel a left).line r).marks =
      Chain.Line.mk (right r) ((Port.channel b right).line r).marks
    rw [marks r,walk]
  change Chain.Channel.mk (Bridge.packets B d c) 4 2
      (Port.channel a left).send (Port.channel a left).line =
    Chain.Channel.mk (Bridge.packets B d c) 4 2
      (Port.channel b right).send (Port.channel b right).line
  rw [send,lines]

theorem sameChan (cold : v.state 0 = Pair.initial B) (x : v.Finished n) (y : v.Finished m)
    (c d : D) : Build.chan cold x c d = Build.chan cold y c d :=
  sheetEq (Port.sheet cold (Native.Joint.atEnd cold x) c d)
    (Port.sheet cold (Native.Joint.atEnd cold y) c d) (walks cold x y c d)

private theorem sameLayout (a : Direct.Bytes B d) {l r : D → Chain.Channel}
    (h : DLayout.Channels B d l) (k : DLayout.Channels B d r) (eq : l = r) :
    DLayout.plan a h = DLayout.plan a k := by
  cases eq
  rfl

private theorem sameClock {a : Q1.Progress.Input} (t : Run a) (d : D)
    {l r : Chain.Channel} (eq : l = r) :
    HEq (Time.clock t d l) (Time.clock t d r) := by
  cases eq
  rfl

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (p : Q1.Progress.Evening.Provider v n) (x : v.Finished n)
    (q : Q1.Progress.Evening.Provider v m) (y : v.Finished m)

theorem planEq (d : D) :
    Consumer.plan (Entrance.channels u p x fit) d =
      Consumer.plan (Entrance.channels u q y fit) d :=
  sameLayout (u.bytes d) (Provided.layout (Entrance.channels u p x fit d))
    (Provided.layout (Entrance.channels u q y fit d))
    (funext fun c => sameChan p.cold x y c d)

theorem plans (d : D) :
    (Entrance.channels u p x fit d).plan = (Entrance.channels u q y fit d).plan :=
  (Provided.samePlan (Entrance.channels u p x fit d) rfl).trans
    ((planEq u fit p x q y d).trans (Provided.samePlan (Entrance.channels u q y fit d) rfl).symm)

theorem clockEq (d c : D) :
    HEq ((Entrance.channels u p x fit d).clock c) ((Entrance.channels u q y fit d).clock c) :=
  sameClock (v.channel c) d (sameChan p.cold x y c d)

theorem tapeEq (d : D) :
    (Entrance.channels u p x fit d).tape = (Entrance.channels u q y fit d).tape :=
  funext fun c => funext fun s => tapes (x.complete c) (y.complete c) d s

#assert_proof_axioms packetEq
#assert_proof_axioms sheetEq
#assert_proof_axioms sameChan
#assert_proof_axioms planEq
#assert_proof_axioms plans
#assert_proof_axioms clockEq
#assert_proof_axioms tapeEq
#print axioms planEq
#print axioms clockEq
end Q1.Progress.Output.Dispatch.W2Cut
