import ODReadPair
import ODObservedCall

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Q1.OccurrenceDelivery (Pos)
open Q1.OccurrenceDelivery.Model (sampleRow)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v t : Pair.Trace B} {m n k : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done

/-- Two active, regular reads of one output position determine one native
    visit and the two field sources on the supplied cut. -/
def AtOutput (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) (k : Nat) : Prop :=
  let X := _root_.W2.Mask.execution Z (WireBridge.slice model0 q k)
  ∀ (d : D) (r : R) (j : Nat) (i : Pos) (a b : Carrier model0 q ⊕ Pulse.Node),
    OutputRead u fit h done q H Z k d r j (.idx i) a →
    OutputRead u fit h done q H Z k d r j (.weight i) b →
    ∃ x : Visit t d m,
      x.row.r = r ∧ number x = j ∧ (Output.keys B d r)[j]? = some (originKey x) ∧
      sampleReference u fit h done q Z k d x.row = sampleRow model0 d x.row ∧
      sampleRow model0 d x.row ∈ referenceRows u fit h done q Z k ∧
      X.readsFrom a = .inl (emitter model0 q x (.idx i)) ∧
      X.readsFrom b = .inl (emitter model0 q x (.weight i)) ∧
      X.readValue a = X.readValue (hostNode (q := q) u fit h done x.row (.idx i)) ∧
      X.readValue b = X.readValue (hostNode (q := q) u fit h done x.row (.weight i)) ∧
      X.readValue (hostNode (q := q) u fit h done x.row (.idx i)) =
        outputWord u d r (originKey x).1 (originKey x).2 (.idx i) ∧
      X.readValue (hostNode (q := q) u fit h done x.row (.weight i)) =
        outputWord u d r (originKey x).1 (originKey x).2 (.weight i) ∧
      X.readValue b < 4294967296

variable {q : Posting t} {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
    {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}

theorem atOutput (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k) :
    AtOutput u fit h done q H Z k := by
  intro d r j i a b idx weight
  obtain ⟨x,rank,pos,key,sampled,present,all⟩ :=
    readRow u fit h done (q := q) (H := H) (Y := Y) (Z := Z) (k := k)
      (d := d) (r := r) (j := j) (f := .idx i) (e := a) ref bound idx
  obtain ⟨rfI,hostI,valueI⟩ := all (.idx i) a idx
  obtain ⟨_,hostW,valueW⟩ := all (.weight i) b weight
  have ok := ref.realization.1.cuts k
  obtain ⟨rfW,rawW⟩ :=
    readAtVisit u fit h done (q := q) (H := H) (Z := Z) (k := k)
      (d := d) (r := r) (j := j) (f := .weight i) (e := b) ok x rank pos weight
  have small : Q1.OccurrenceDelivery.HostSample.readField model0 d x.row (.weight i) <
      4294967296 :=
    Q1.OccurrenceDelivery.HostSample.weightBound model0 d x.row i
  have width := lt_of_eq_of_lt (α := Nat) rawW small
  refine ⟨x,rank,pos,key,sampled,present,rfI,rfW,hostI,hostW,?_,?_,width⟩
  · exact hostI.symm.trans valueI
  · exact hostW.symm.trans valueW

/-- On any actual visit the two native host events supply the input pair. -/
theorem hostOutputPair (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {d : D} (x : Visit t d m) (i : Pos) :
    OutputRead u fit h done q H Z k d x.row.r (number x) (.idx i)
      (hostNode (q := q) u fit h done x.row (.idx i)) ∧
    OutputRead u fit h done q H Z k d x.row.r (number x) (.weight i)
      (hostNode (q := q) u fit h done x.row (.weight i)) :=
  ⟨hostOutputRead u fit h done (q := q) (H := H) (Y := Y) (Z := Z) (k := k) (d := d) ref bound x (.idx i),
    hostOutputRead u fit h done (q := q) (H := H) (Y := Y) (Z := Z) (k := k) (d := d) ref bound x (.weight i)⟩

def ActualPairs (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) (k : Nat) : Prop :=
  ∀ (d : D) (x : Visit t d m) (i : Pos),
    OutputRead u fit h done q H Z k d x.row.r (number x) (.idx i)
      (hostNode (q := q) u fit h done x.row (.idx i)) ∧
    OutputRead u fit h done q H Z k d x.row.r (number x) (.weight i)
      (hostNode (q := q) u fit h done x.row (.weight i))

theorem supplyPairs (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k) :
    ActualPairs u fit h done q H Z k :=
  fun d x i => hostOutputPair u fit h done (q := q) (H := H) (Y := Y) (Z := Z)
    (k := k) (d := d) ref bound x i

#assert_proof_axioms supplyPairs
#assert_proof_axioms AtOutput
#assert_proof_axioms atOutput
#assert_proof_axioms hostOutputPair
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
