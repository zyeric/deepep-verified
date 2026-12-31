import ODReference
import ODByteView

/-!
The same visit supplies the native output coordinate, the observer event
and both actual returned words. The byte chart interprets abstract output
cells relative to allocation identity. The absolute source token stays
in the ledger and is never an argument of the byte decoder.
-/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Q1.OccurrenceDelivery
open Q1.OccurrenceDelivery.Model (batch layout sampleFields)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- First byte of each field. A hidden word is four consecutive bytes. -/
def tensorCell (z : Dest) (j : Nat) : F → ByteView.Address
  | .x w => ⟨z,.hidden,1536*j + 4*w.val⟩
  | .domain => ByteView.srcAt z j
  | .mask => ByteView.maskAt z j
  | .idx i => ByteView.idxAt z j i
  | .weight i => ByteView.wtAt z j i

private theorem indexWidth {w : Nat} (legal : Nvl.Pack.admissible w) :
    w < 18446744073709551616 := by
  unfold Nvl.Pack.admissible Nvl.Pack.invalid at legal
  omega

variable {B : Launch} {v t : Pair.Trace B} {m n k : Nat} {d : D} {q : Posting t}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
    {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}

/-- The measured value is sampled on the selected posting and cut.
Activity and the matching abstract address are proved separately. -/
def tensorLoad (q : Posting t) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (k : Nat) (x : Visit t d m) (f : F) : ByteView.Load :=
  ⟨tensorCell (d,x.row.r) (number x) f,
   (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readValue
     (hostNode (q := q) u fit h done x.row f)⟩

/-- This is an observation on the supplied visit, even when several
positions have identical experts and weights. -/
structure VisibleAt (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) (k : Nat)
    (x : Visit t d m) (r : Q1.OccurrenceDelivery.Row) : Prop where
  sample : sampleReference u fit h done q Z k d x.row = r
  key : r.key = ((d,x.row.r),originKey x)
  index : (Output.keys B d x.row.r)[number x]? = some (originKey x)
  address : ∀ f : F,
    (_root_.W2.Mask.program (WireBridge.code model0 q H) (WireBridge.slice model0 q k)).address
        (hostNode (q := q) u fit h done x.row f) =
      .inl (((model0).source.m d).addr (.output x.row.r (number x) f))
  active : ∀ f : F, EveningC.Read
    (_root_.W2.Mask.program (WireBridge.code model0 q H) (WireBridge.slice model0 q k))
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k))
    (hostNode (q := q) u fit h done x.row f) (.inl (emitter model0 q x f))
    (tensorLoad u fit h done q Z k x f).word
  words : ∀ f : F, (tensorLoad u fit h done q Z k x f).word = resultWord u x f
  decoded : ∀ i : Pos,
    ByteView.decode (tensorLoad u fit h done q Z k x (.idx i))
        (tensorLoad u fit h done q Z k x (.weight i)) =
      some ((d,x.row.r),number x,i,r.idx i,r.weightBits i)
  fields : ∀ i : Pos, (r.idx i,r.weightBits i) = expected (batch u) (layout u) r.dst r.tok i

theorem visibleAt (ref : Reference u fit h done same cold q H Y Z)
    (bound : m ≤ k) (small : Fits (layout u)) (x : Visit t d m)
    {r : Q1.OccurrenceDelivery.Row} (row : sampleReference u fit h done q Z k d x.row = r) :
    VisibleAt u fit h done q H Z k x r := by
  subst r
  have loaded (f : F) : (tensorLoad u fit h done q Z k x f).word =
      HostSample.readField model0 d x.row f :=
    rowValue u fit h done ref bound x.row f
  refine ⟨rfl,rfl,x.row.actual.source,?_,?_,?_,?_,?_⟩
  · intro f
    have a := ((model0).observers.ordered d).cell x.row f
    exact congrArg Sum.inl (a.address.trans ((model0).shares d x.row f).symm)
  · intro f
    rw [loaded f]
    exact hostRead u fit h done ref bound x f
  · intro f
    have seen := (HostSample.seen model0 d x.row f).value
    exact (loaded f).trans (seen.trans (fromInput u d x.row.r (originKey x).1 (originKey x).2 f))
  · intro i
    refine (ByteView.decode_iff ..).mpr ⟨rfl,rfl,?_,?_,rfl,rfl⟩
    · rw [loaded (.idx i)]
      exact indexWidth (HostSample.idxLegal model0 d x.row i (small (d,x.row.r)))
    · rw [loaded (.weight i)]
      exact HostSample.weightBound model0 d x.row i
  · intro i
    rw [sample_eq u fit h done ref bound x.row]
    exact sampleFields model0 d x.row small i

def Visible (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) (k : Nat)
    (r : Q1.OccurrenceDelivery.Row) : Prop :=
  ∃ d, ∃ x : Visit t d m, VisibleAt u fit h done q H Z k x r

theorem visibleOfMem (ref : Reference u fit h done same cold q H Y Z)
    (bound : m ≤ k) (small : Fits (layout u))
    (r : Q1.OccurrenceDelivery.Row) (mem : r ∈ referenceRows u fit h done q Z k) :
    Visible u fit h done q H Z k r := by
  obtain ⟨d,x,row,_⟩ := located u fit h done ref bound r mem
  exact ⟨d,x,visibleAt u fit h done ref bound small x row⟩

#assert_proof_axioms tensorCell
#assert_proof_axioms tensorLoad
#assert_proof_axioms VisibleAt
#assert_proof_axioms visibleAt
#assert_proof_axioms Visible
#assert_proof_axioms visibleOfMem

end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
