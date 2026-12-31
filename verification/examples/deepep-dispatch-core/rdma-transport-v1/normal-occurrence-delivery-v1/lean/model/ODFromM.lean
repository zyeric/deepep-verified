import ODCut
import MNEnd

/-! Occurrence delivery reads the observers of the model already selected by M.
    Connect each such observation to the active host read on its reference cut. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F K)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {B : Launch} {v t : Pair.Trace B} {m n k : Nat} {d : D} {q : Posting t}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
    {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}
local notation "cutP" k:arg => _root_.W2.Mask.program (WireBridge.code model0 q H)
  (WireBridge.slice model0 q k)
local notation "cutX" k:arg => _root_.W2.Mask.execution Z (WireBridge.slice model0 q k)

abbrev hostNode (x : Direct.Row t d m) (field : F) : Carrier model0 q ⊕ Pulse.Node :=
  .inl (.inl (DHost.sample ((model0).observers.host d) x field))

abbrev observedValue (x : Direct.Row t d m) (field : F) : Nat :=
  (model0).source.g.x.readValue (DHost.sample ((model0).observers.host d) x field)

/-- The host read of the fixed model row is active on this very reference
    cut and takes its value from the native output event. -/
theorem hostRead (ref : Reference u fit h done same cold q H Y Z) (cut : m ≤ k)
    (x : Visit t d m) (field : F) :
    EveningC.Read (cutP k) (cutX k) (hostNode (q := q) u fit h done x.row field)
      (.inl (emitter model0 q x field)) (observedValue u fit h done x.row field) := by
  have valid := ref.realization.1.cuts k
  have cert := ref.observations.call.result
  have value := ((model0).checked.1.same d x.row field).2.1.value
  exact (Definite.hostOnly u fit h done cert.strength.fixed cert.recorded valid x field _ _).mpr
    ⟨cut,rfl,value.trans (fromInput u d x.row.r (originKey x).1 (originKey x).2 field)⟩

/-- Input to a row-field expansion on the M execution. The proof uses the
    same decoded row and reads a concrete host node of the selected cut. -/
theorem rowRead (ref : Reference u fit h done same cold q H Y Z) (cut : m ≤ k)
    (x : Direct.Row t d m) (field : F) :
    ∃ w, EveningC.Read (cutP k) (cutX k) (hostNode (q := q) u fit h done x field)
      w (observedValue u fit h done x field) := by
  obtain ⟨clock,line⟩ := Q1.Progress.Output.line h.cold x.actual
  let visit : Visit t d m := ⟨x,clock,line⟩
  exact ⟨_,hostRead u fit h done ref cut visit field⟩

theorem rowValue (ref : Reference u fit h done same cold q H Y Z) (cut : m ≤ k)
    (x : Direct.Row t d m) (field : F) :
    (cutX k).readValue (hostNode (q := q) u fit h done x field) =
      observedValue u fit h done x field := by
  obtain ⟨_,read⟩ := rowRead u fit h done ref cut x field
  exact read.loaded

/-- This transfer keeps the native signed expert interpretation and the
    original 32-bit weight word on the chosen reference. -/
theorem signedAt (ref : Reference u fit h done same cold q H Y Z) (cut : m ≤ k)
    (x : Direct.Row t d m) (a : K) (width : u.lo d x.r + u.experts d x.r < 2147483648) :
    (Nvl.Pack.signed ((cutX k).readValue (hostNode (q := q) u fit h done x (.idx a))),
      (cutX k).readValue (hostNode (q := q) u fit h done x (.weight a))) =
      Nvl.Pack.spec (u.lo d x.r) (u.experts d x.r)
        (Nvl.Pack.signed (u.data x.item.source (x.item.key B).2 (1544+a.val)))
        (u.data x.item.source (x.item.key B).2 (1548+a.val)) := by
  rw [rowValue u fit h done ref cut x (.idx a), rowValue u fit h done ref cut x (.weight a)]
  exact (Late.output model0).signed d x a width

/-- The first cut supplied by M for an unchanged trace, including the original
    observers and the reference of each actual posting. -/
theorem fromStream {X : Execution Pulse.Node Nat} (cold : v.state 0 = Pair.initial B)
    (log : Poll.Stream v X) (service : Transit.Scheduled v)
    (front : ∃ g, Poll.Frontier v X g) (votes : ∀ n, Ballot.Covered v n) :
    ∃ m, (∀ j, AllSources u fit v j → j = m) ∧ ∃ call : Established u fit v m,
      let atM := call.history.1.progress.readings m
      let done := call.history.1.progress.first.1
      let model := W2.Rise.model u fit atM done
      Late.OutputAt model ∧
        ∀ q : Posting v, ∃ H Y Z, ∀ n, ∀ same : Viability.PairedSame v v n,
          Reference u fit atM done same cold q H Y Z := by
  obtain ⟨m,⟨call,each⟩,only⟩ := (usingStream u fit cold log).mp ⟨service,front,votes⟩
  refine ⟨m,only,call,Late.output _,?_⟩
  intro q
  obtain ⟨H,Y,Z,ref⟩ := each q
  exact ⟨H,Y,Z,fun n same => ref v n same cold⟩

#assert_proof_axioms hostRead
#assert_proof_axioms rowRead
#assert_proof_axioms rowValue
#assert_proof_axioms signedAt
#assert_proof_axioms fromStream
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
