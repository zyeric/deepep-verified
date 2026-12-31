import AMSpace

/-! All reached fields, with the private buffer as a first-class
producer/consumer pair. A Port is a use, not an equivalence class of
events. Different uses can name one store or two reads of the same word. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Execution)
open Direct (Stage cell ticket)
open EveningC (Read readOf)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Posting Event fill pull)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

inductive Layer
  | data (t : Stage)
  | work (f : F)

structure Port {B : Launch} (v : Pair.Trace B) (n : Nat) where
  d : D
  visit : Visit v d n
  layer : Layer

namespace Port
variable {B : Launch} {v : Pair.Trace B} {n : Nat} (a : Port v n)

def name := match a.layer with
  | .data t => a.visit.name t
  | .work f => a.visit.privateName f

def gen := match a.layer with
  | .data t => ticket a.visit.row t
  | .work _ => a.visit.issue.j

def word (u : DLayout.SharedInput B) := match a.layer with
  | .data t => a.visit.word u t
  | .work f => (u.bytes a.d).wire a.visit.row f

def rd (p : Posting v) := match a.layer with
  | .data t => a.visit.readAt p t
  | .work f => pull p a.visit.issue f

def wr (p : Posting v) := match a.layer with
  | .data t => a.visit.writeAt p t
  | .work f => fill p a.visit.issue f

variable {u : DLayout.SharedInput B}

def read (s : Source v n u) := match a.layer with
  | .data t => (s.m a.d).read a.visit.row t
  | .work f => s.read a.d a.visit.row f

def write (s : Source v n u) := match a.layer with
  | .data t => (s.m a.d).writer a.visit.row t
  | .work f => s.write a.d a.visit.row f

theorem reached : a.name.reached v n := by
  obtain ⟨d,x,t|f⟩ := a
  · exact x.reached t
  · trivial

theorem physical (s : Source v n u) :
    Read s.g.p s.g.x (a.read s) (a.write s) (a.word u) ∧
    s.g.p.address (a.write s) = a.name.provider s := by
  obtain ⟨d,x,t|f⟩ := a
  · exact ⟨readDevice x t s,x.plane s t⟩
  have prov := s.provider d
  have pair := prov.capture x.row f
  exact ⟨readOf s.g.ok (prov.flight.buffer.load x.row f)
    ((prov.flight.supply x.row f).cause s.g.ok) pair.1 pair.2,x.privatePlane s f⟩

variable {cold : v.state 0 = Pair.initial B} {p : Posting v}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p

theorem logical (run : LocalRun u cold R X) :
    Read (ordered (program base) R) X (a.rd p) (a.wr p) (a.word u) ∧
    (base).addr (a.wr p) = a.name.logical := by
  obtain ⟨d,x,t|f⟩ := a
  · exact ⟨readLogical u cold x t run,x.localName u cold p t⟩
  · exact ⟨run.reads (pull p x.issue f) rfl,x.privateLocal u cold p f⟩

def Key.dest : Key → D
  | .rdma d .. | .buffer d .. | .nvl d .. | .tile d .. | .output d .. => d

theorem owner : Key.dest a.name = a.d := by
  obtain ⟨d,x,t|f⟩ := a
  · cases t <;> rfl
  · rfl

theorem address (b : Port v n) (run : LocalRun u cold R X)
    {s : Source v n u} (sep : Separates s) :
    ((base).addr (a.wr p) = (base).addr (b.wr p) ↔ a.name = b.name) ∧
    (s.g.p.address (a.write s) = s.g.p.address (b.write s) ↔ a.name = b.name) := by
  rw [(a.logical run).2,(b.logical run).2,(a.physical s).2,(b.physical s).2,
    ← sep.alias a.reached b.reached,Channel.Key.injective]
  exact ⟨Iff.rfl,Iff.rfl⟩

#assert_proof_axioms physical
#assert_proof_axioms logical
#assert_proof_axioms owner
#assert_proof_axioms address
#print axioms address
end Port
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
