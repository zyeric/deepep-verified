import ForwarderBatchTypes

namespace N9.CoordinatorWindow.Projected
open N9.ForwarderBatch

def activeOwner (dst : Fin 2) (reader : Reader) : Owner :=
  ⟨⟨dst.val * 8, by have := dst.isLt; omega⟩, reader⟩

abbrev WarpLane := Fin 32

def activeLane (src : Source) : WarpLane := ⟨src.val, by have := src.isLt; omega⟩

def laneSource (lane : WarpLane) : Source :=
  if h : lane.val < 2 then ⟨lane.val, h⟩ else 0

@[simp] theorem lane_source_active (src : Source) : laneSource (activeLane src) = src := by
  simp [laneSource, activeLane, src.isLt]

/-- The relative word on the issuer or on the remote PE. The fixed launch
uses channel 0, NVL index 0, and a 64-bit symmetric head cell per destination. -/
structure HeadWord where
  rank : Rank
  channel : Nat
  destinationRow : Fin 2
  deriving DecidableEq, Repr

def headWord (dst src : Fin 2) : HeadWord :=
  ⟨(activeOwner dst 0).senderRank src, 0, dst⟩

def HeadWord.byteOffset (word : HeadWord) : Nat := 9504 + 8 * word.destinationRow.val

/-- A load in the source scan, between two actions of the joint tape. A
`none` origin denotes the initialized value after the shared barrier.
`some i` denotes the actual source writer occurrence at tape index `i`. -/
structure Load (Address Value : Type) where
  epoch : Nat
  cut : Nat
  address : Address
  value : Value
  origin : Option Nat
  deriving DecidableEq, Repr

structure Visit where
  flag : Load Owner Bool
  report : Option (Load ReportAddress Nat)
  deriving DecidableEq, Repr

def Visit.lastCut (visit : Visit) : Nat := (visit.report.map (·.cut)).getD visit.flag.cut

def Visit.contribution (visit : Visit) : Option Nat :=
  if visit.flag.value then none else visit.report.map (·.value)

structure ScanId where
  epoch : Nat
  destination : Fin 2
  iteration : Nat
  lane : WarpLane
  deriving DecidableEq, Repr

/-- Invocation of the source non-fetch add. The PE is within the ordinary
same-NVL-rank NVSHMEM team. The QP field is the argument at the CUDA call. -/
structure AtomicAdd where
  id : ScanId
  cut : Nat
  word : HeadWord
  peerPE : Nat
  qpArgument : Nat
  localPeer : Bool
  oldHead : Nat
  delta : Nat
  newHead : Nat
  deriving DecidableEq, Repr

/-- One normal pass of the designated coordinator warp. Inactive source
lanes still visit rows for source 0 and participate in the all-empty vote. -/
structure Scan (dst : Fin 2) where
  epoch : Nat
  iteration : Nat
  startCut : Nat
  voteCut : Nat
  visits : WarpLane → Reader → Visit
  oldHead : WarpLane → Nat
  exitVote : Bool
  commitMask : WarpLane → Bool
  issueCut : WarpLane → Nat
  adds : WarpLane → Option AtomicAdd

abbrev rdmaChunk : Nat := 2

def Scan.values {dst : Fin 2} (scan : Scan dst) (lane : WarpLane) : List Nat :=
  (List.finRange 8).filterMap fun reader => (scan.visits lane reader).contribution

/-- `none` represents the untouched `INT_MAX` seed. Each contributing
report is a normal N9 ordinal, at most eight. -/
def Scan.minimum {dst : Fin 2} (scan : Scan dst) (lane : WarpLane) : Option Nat :=
  (scan.values lane).min?

def Scan.allEmpty {dst : Fin 2} (scan : Scan dst) : Bool :=
  (List.finRange 32).all fun lane => (scan.minimum lane).isNone

def Scan.enabled {dst : Fin 2} (scan : Scan dst) (lane : WarpLane) : Bool :=
  match scan.minimum lane with
  | none => false
  | some m => !scan.exitVote && decide (lane.val < 2 ∧ scan.oldHead lane + rdmaChunk ≤ m)

/-- The threshold decides whether to return credit. The add returns the
whole difference from the coordinator's previous head to the sampled minimum. -/
def Scan.expectedAdd {dst : Fin 2} (scan : Scan dst) (lane : WarpLane) : Option AtomicAdd :=
  if scan.enabled lane then
    (scan.minimum lane).map fun m =>
      ⟨⟨scan.epoch, dst, scan.iteration, lane⟩, scan.issueCut lane, headWord dst (laneSource lane),
        (laneSource lane).val, 1, decide (laneSource lane = dst), scan.oldHead lane,
        m - scan.oldHead lane, m⟩
  else none

def Scan.nextHead {dst : Fin 2} (scan : Scan dst) (lane : WarpLane) : Nat :=
  ((scan.expectedAdd lane).map AtomicAdd.newHead).getD (scan.oldHead lane)

end N9.CoordinatorWindow.Projected
