import ODFromM

/-! Read the reference itself. The only enumeration is the ledger of t.
    The model host supplies event identifiers, never replacement values. -/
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

def sampleReference (q : Posting t) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (k : Nat) (d : D) (x : Direct.Row t d m) : Q1.OccurrenceDelivery.Row :=
  let read := fun f => (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readValue
    (hostNode (q := q) u fit h done x f)
  { dst := (d,x.r)
    tok := x.item.key B
    idx := fun i => Nvl.Pack.signed (read (.idx i))
    weightBits := fun i => read (.weight i) }

def referenceRows (q : Posting t) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (k : Nat) : List Q1.OccurrenceDelivery.Row :=
  (List.finRange 2).flatMap fun d =>
    (domainRows h.cold d m).map (sampleReference u fit h done q Z k d)

theorem sample_eq (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    (x : Direct.Row t d m) :
    sampleReference u fit h done q Z k d x = sampleRow model0 d x := by
  have equal := funext (rowValue u fit h done ref bound x)
  unfold sampleReference
  dsimp only
  have a := funext fun i => congrArg Nvl.Pack.signed (congrFun equal (.idx i))
  have b := funext fun i => congrFun equal (.weight i)
  rw [a,b]
  rfl

/-- List equality, including order and multiplicity, for every supported
    post-completion cut of this same reference. -/
theorem rows_eq (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k) :
    referenceRows u fit h done q Z k = actualRows model0 := by
  have eq : sampleReference u fit h done q Z k = sampleRow model0 :=
    funext fun _ => funext fun x => sample_eq u fit h done ref bound x
  unfold referenceRows
  rw [eq]
  rfl

/-- Exact event identity, absolute output index, and native writer for
    each row. RowAt.index and RowAt.ordinal give the two coordinates of
    the same number. No decoder of token IDs from host data is assumed. -/
def Located (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Y : Execution (Carrier model0 q) Nat) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (k : Nat) (r : Q1.OccurrenceDelivery.Row) : Prop :=
  ∃ d, ∃ x : Visit t d m,
    sampleReference u fit h done q Z k d x.row = r ∧
    sampleRow model0 d x.row = r ∧
    r.key = ((d,x.row.r),originKey x) ∧
    (Output.keys B d x.row.r)[number x]? = some (originKey x) ∧
    RowAt model0 q H Y x ∧
    ∀ f : F, EveningC.Read
      (_root_.W2.Mask.program (WireBridge.code model0 q H) (WireBridge.slice model0 q k))
      (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k))
      (hostNode (q := q) u fit h done x.row f) (.inl (emitter model0 q x f))
      (observedValue u fit h done x.row f)

theorem located (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    (r : Q1.OccurrenceDelivery.Row) (mem : r ∈ referenceRows u fit h done q Z k) :
    Located u fit h done q H Y Z k r := by
  rw [rows_eq u fit h done ref bound] at mem
  obtain ⟨d,x,rfl⟩ := (memActual model0 r).mp mem
  obtain ⟨clk,line⟩ := Q1.Progress.Output.line h.cold x.actual
  let visit : Visit t d m := ⟨x,clk,line⟩
  have cert := ref.observations.call.result
  have pos := rowAt cert.strength.fixed cert.recorded visit
  exact ⟨d,visit,sample_eq u fit h done ref bound x,rfl,rfl,pos.index,pos,
    hostRead u fit h done ref bound visit⟩

theorem deliveryAt (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    (mask : u.Routed) (small : Fits (layout u)) (part : UniqueOwners (batch u) (layout u)) :
    Q1.OccurrenceDelivery.Delivery (batch u) (layout u) (referenceRows u fit h done q Z k) := by
  rw [rows_eq u fit h done ref bound]
  exact Q1.OccurrenceDelivery.Model.cut model0 mask small part

#assert_proof_axioms sampleReference
#assert_proof_axioms referenceRows
#assert_proof_axioms sample_eq
#assert_proof_axioms rows_eq
#assert_proof_axioms located
#assert_proof_axioms deliveryAt
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
