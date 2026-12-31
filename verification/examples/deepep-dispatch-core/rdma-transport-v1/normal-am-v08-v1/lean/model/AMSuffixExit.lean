import AMSuffixPaths
import AMSuffixJoint

/-! Only two sorts of old causes need checking for the complete
graph. In the second sort the endpoint is a metadata inspection.
Its first step out of the prefix must be an adjacent same-address
write. The inspection is not identified with a provider read. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue byCut)
open Cross (Match SamePrefix)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i j : Event q} {a b : Event p}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
    {C : (Issue w → Nat) → Prop}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "base" => steps u h.cold q
local notation "prog" => ordered (program new) base
local notation "rel" => edges u cold h.cold n q X
local notation "small" => minimal u cold h.cold n q X
local notation "maskX" => _root_.W2.Mask.execution

variable {e f : z.source.g.E} {k : Event q}
local notation "img" => Channel.Image q z.source
local notation "sent" => Channel.Contains q z.source rel z.source.g.x.cause

def ProjectsAll (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (q : Posting w) (X : Execution (Event p) Nat) :=
  ∀ a b e f, Projects z cold n q a e → Projects z cold n q b f →
    X.cause a b → z.source.g.x.cause e f

def NextWrite (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (q : Posting w) (X : Execution (Event p) Nat) :=
  let s := _root_.W2.Stream.trace u.bytes h.cold q
  ∀ a b j k e f, Projects z cold n q a e → Match u cold h.cold n b j →
    Channel.Inspects b → X.cause a b → basis (program s) j k → ¬ byCut s n k →
    Channel.Image q z.source k f → z.source.g.x.cause e f

theorem components (all : sent) :
    ProjectsAll z n cold q X ∧ NextWrite z n cold q X := by
  constructor
  · rintro a b e f ⟨i,l,x⟩ ⟨j,r,y⟩ edge
    exact all i j e f x y (.edge (.inr ⟨a,b,l,r,edge⟩))
  rintro a b j k e f ⟨i,l,x⟩ r _ edge adj _ y
  exact all i k e f x y (.join (.edge (.inr ⟨a,b,l,r,edge⟩)) (.edge (.inl (.inl adj))))

theorem sendRecorded (direct : ProjectsAll z n cold q X) (x : img i e) (y : img j f)
    (hit : Recorded u cold h.cold n X i j) : z.source.g.x.cause e f := by
  obtain ⟨a,b,l,r,edge⟩ := hit
  exact direct a b e f ⟨i,l,x⟩ ⟨j,r,y⟩ edge

theorem afterCheck (fixed0 : OnGraph z) (seen : Channel.Inspects j) (step : base j k) :
    basis (program new) j k ∧ (new).access k = .write ∧ ∃ f, img k f := by
  rcases step with adj|dep
  · have rd := (Channel.inspections (n := m) h.cold q u j seen).1
    have wr := read_left rd adj.1
    refine ⟨adj,wr,?_⟩
    obtain ⟨b,rfl⟩ := (Channel.stores h.cold done q u k).mp wr
    exact ⟨_,.wr b⟩
  obtain ⟨x,_,l,_,_⟩ := Channel.selected z.source h.cold done dep
  exact ((((fixed0.images q).domain j).mp ⟨x,l⟩).2 seen).elim

theorem sendFirst (given : GraphLift z n cold X Y) (direct : ProjectsAll z n cold q X)
    (next : NextWrite z n cold q X) (x : img i e) (y : img k f)
    (hit : Recorded u cold h.cold n X i j) (seen : Channel.Inspects j) (step : base j k) :
    z.source.g.x.cause e f := by
  by_cases top : byCut new n k
  · exact sendRecorded direct x y (trimmed given.original.original given.original.run.valid
      (.join (.edge (.inr hit)) (.edge (.inl step))) top)
  obtain ⟨a,b,l,r,edge⟩ := hit
  exact next a b j k e f ⟨i,l,x⟩ r (inspectAcross r.swap seen) edge
    (afterCheck given.fixed seen step).1 top y

#assert_proof_axioms components
#assert_proof_axioms sendRecorded
#assert_proof_axioms afterCheck
#assert_proof_axioms sendFirst
#print axioms sendFirst
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
