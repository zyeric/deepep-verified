import ODInput
import ODHostRanges

/-! Row identity comes from the consumed item's ledger coordinate. Both
fields at each of the four positions are the host observer's actual reads. -/
namespace Q1.OccurrenceDelivery.Model
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Q1.Progress.Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Entrance.Supplied u fit h done) (d : D) (x : Direct.Row v d n)

def sampleRow : Q1.OccurrenceDelivery.Row where
  dst := (d, x.r)
  tok := x.item.key B
  idx k := Nvl.Pack.signed (HostSample.readIdx q d x k)
  weightBits k := HostSample.readWeight q d x k

theorem sampleFields (small : Q1.OccurrenceDelivery.Fits (layout u)) (k : Pos) :
    ((sampleRow q d x).idx k, (sampleRow q d x).weightBits k) =
      expected (batch u) (layout u) (sampleRow q d x).dst (sampleRow q d x).tok k :=
  HostSample.naturalFields q d x k (small (d, x.r))

theorem sampleWeightBound (k : Pos) : (sampleRow q d x).weightBits k < 4294967296 :=
  HostSample.weightBound q d x k

theorem sampleDomain :
    HostSample.readField q d x .domain = (sampleRow q d x).tok.1.val :=
  HostSample.domain q d x

#assert_proof_axioms sampleRow
#assert_proof_axioms sampleFields
#assert_proof_axioms sampleWeightBound
#assert_proof_axioms sampleDomain
end
end Q1.OccurrenceDelivery.Model
