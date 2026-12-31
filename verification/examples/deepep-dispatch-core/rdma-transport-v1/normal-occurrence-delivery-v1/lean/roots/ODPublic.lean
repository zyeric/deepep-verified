import ODRun

/-! Use the original ODRun as-is. Expose the public list statement and
    event-level tests for the cut, writer, and list offset. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Q1.OccurrenceDelivery (Delivery RowsOK Fits)
open Q1.OccurrenceDelivery.Model (batch layout sampleRow actualRows memActual UniqueOwners)
open Q1.OccurrenceDelivery.Ledger (domainRows)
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

/-- The flattened list offset is not the native output number.
    The member at this offset carries its own native index witness. -/
theorem locatedAt (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {i : Nat} {r : Q1.OccurrenceDelivery.Row}
    (atIndex : (referenceRows u fit h done q Z k)[i]? = some r) :
    Located u fit h done q H Y Z k r :=
  located u fit h done ref bound r (List.mem_of_getElem? atIndex)

/-- Equal data do not justify changing the emitter. The actual read-from
    source fixes domain, reader, original input key and the exact field. -/
theorem sourceIdentity (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {d' : D} (x : Visit t d m) (y : Visit t d' m) (f b : F) :
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) = .inl (emitter model0 q y b) ↔
        d = d' ∧ x.row.r = y.row.r ∧ originKey x = originKey y ∧ f = b := by
  rw [(hostRead u fit h done ref bound x f).source,Sum.inl.injEq]
  constructor
  · intro writer
    have cert := ref.observations.call.result
    apply (Eve.alias_iff (p := q) cert.strength.fixed H x y f b).mp
    rw [writer]
  rintro ⟨rfl,reader,key,rfl⟩
  rw [sameVisit x y reader (.inl key)]

/-- The mask restricts activity and edges while the raw value function
    remains total. A value by itself does not witness a completed read. -/
theorem active_iff (ref : Reference u fit h done same cold q H Y Z)
    (x : Visit t d m) (f : F) (k : Nat) :
    (∃ w a, EveningC.Read
      (_root_.W2.Mask.program (WireBridge.code model0 q H) (WireBridge.slice model0 q k))
      (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k))
      (hostNode (q := q) u fit h done x.row f) w a) ↔ m ≤ k := by
  constructor
  · rintro ⟨w,a,read⟩
    have cert := ref.observations.call.result
    have valid := ref.realization.1.cuts k
    exact ((Definite.hostOnly u fit h done cert.strength.fixed cert.recorded
      valid x f w a).mp read).1
  intro bound
  exact ⟨_,_,hostRead u fit h done ref bound x f⟩

#assert_proof_axioms locatedAt
#assert_proof_axioms sourceIdentity
#assert_proof_axioms active_iff
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence

namespace Q1.OccurrenceDelivery
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open Model (batch layout UniqueOwners)
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

/-- List form of the original-trace theorem. The observer is chosen once.
    The position-free projection still carries source/token provenance.
    The public inverse does not try to reconstruct a hidden position. -/
theorem originalTrace {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (service : Transit.Scheduled v) (front : ∃ g, Poll.Frontier v X g)
    (votes : ∀ n, Ballot.Covered v n) (mask : u.Routed) (small : Fits (layout u))
    (part : UniqueOwners (batch u) (layout u)) :
    ∃ m, (∀ j, AllSources u fit v j → j = m) ∧ ∃ call : Established u fit v m,
      let live := call.history.1.progress.readings m
      let stop := call.history.1.progress.first.1
      ∀ q : Posting v, ∃ H Y Z, OnPosting u fit live stop X q H Y Z ∧
        ∀ k, m ≤ k →
          let rows := referenceRows u fit live stop q Z k
          let b := batch u
          let l := layout u
          (received rows).Perm ((sent b).map (encode l)) ∧
          (∀ x ∈ sent b, decode l (encode l x) = x) ∧
          (validReceived rows).Perm ((validSent b).map (dispatch l)) ∧
          (∀ x ∈ validSent b, recover l (dispatch l x) = x) ∧
          ((validReceived rows).map (recover l)).Perm (validSent b) ∧
          (validReceived rows).length = (validSent b).length ∧
          ∀ w ∈ validReceived rows, w.localExpert < l.width w.dst ∧
            w.localExpert < 2147483648 ∧ w.weightBits < 4294967296 ∧
            (weightWord w.weightBits).toNat = w.weightBits := by
  obtain ⟨m,⟨call,_,posts⟩,only⟩ :=
    Occurrence.run u fit cold log service front votes mask small part
  refine ⟨m,only,call,?_⟩
  intro _ _ q
  obtain ⟨H,Y,Z,same⟩ := posts q
  refine ⟨H,Y,Z,same,?_⟩
  intro k bound
  have d := same.delivered k bound
  exact ⟨d.tagged,d.leftInv,d.delivered,d.inverse,d.restored,d.length,
    fun _ mem => d.bounds (Model.inputRouting small part) mem⟩

#assert_proof_axioms originalTrace
end
end Q1.OccurrenceDelivery
