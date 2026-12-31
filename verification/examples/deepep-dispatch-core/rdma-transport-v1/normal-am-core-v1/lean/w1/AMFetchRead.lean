import AMFetchGate

/-! Read statements in the actual restricted programs, with both
device reads tied to the one output store. Any LocalRun supplies the
logical read, including runs using only the field-specific order. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Consistent Execution Program)
open CommVerify.DeepEP.Normal (F)
open EveningC.SerialCut (program)
open EveningC (Read)
open _root_.W2.Stream (Posting Event byCut)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 23500000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

theorem retained_iff {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {s : E → Prop} {i j : E} {value : Nat}
    (ok : Consistent (maskP P s) (maskX X s)) (full : Read P X i j value) :
    Read (maskP P s) (maskX X s) i j value ↔ s i :=
  ⟨fun on0 => on0.earlier.2.1,retain ok full⟩

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}

def DeviceSample (z : Supplied u fit h done) (k : Nat) (i w : z.source.g.E) (value : Nat) :=
  let live := W2.Full.prefixAt z k
  Read (maskP z.source.g.p live) (maskX z.source.g.x live) i w value

def StreamSample (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) (k : Nat)
    (a : Visit v d n) (f : F) (value : Nat) :=
  let sch := _root_.W2.Stream.trace u.bytes cold p
  let live := byCut sch k
  Read (maskP (ordered (program sch) R) live) (maskX X live)
    (a.readAt p (.output f)) (a.writeAt p (.output f)) value

theorem logicalSample (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (run : LocalRun u cold R X) (a : Visit v d n) (f : F) (k : Nat) :
    StreamSample u cold R X k a f (a.word u (.output f)) ↔ a.clock.finish < k :=
  (retained_iff (run.cuts k) (readLogical u cold a (.output f) run)).trans
    (logicalGates a u cold p p.tick (.output f) k).1

theorem fetchSamples (cut : FetchCut.Interior z) (main : Endpoint z) (host : HostSource z)
    (a : Visit v d n) (f : F) (k : Nat) :
    let out := (z.source.m d).writer a.row (.output f)
    let value := a.word u (.output f)
    (DeviceSample z k (queueRead z a.row f) out value ↔ n ≤ k) ∧
    (DeviceSample z k (DHost.sample (z.observers.host d) a.row f) out value ↔ n ≤ k) ∧
    (DeviceSample z k ((z.source.m d).read a.row (.output f)) out value ↔ n ≤ k) := by
  obtain ⟨_,queue,sample,_⟩ := queueNames z a.row f
  have ok := main.data.timing.family.check k
  have complete := (main.progress.first.iff h.cold k).symm
  have dev := (queueOutside cut a.row f).2 k
  have endAt := (cut.host d a.row.r (a.row.item.row B d a.row.r) f).2 k
  have atHost := (retained_iff ok sample).trans (endAt.trans complete)
  refine ⟨(retained_iff ok queue).trans (dev.trans complete),atHost,?_⟩
  rw [host]
  exact atHost

#assert_proof_axioms retained_iff
#assert_proof_axioms logicalSample
#assert_proof_axioms fetchSamples
#print axioms logicalSample
#print axioms fetchSamples
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
