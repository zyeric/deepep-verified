namespace N9.ForwarderBatch

abbrev Source := Fin 2
abbrev Reader := Fin 8
abbrev Rank := Fin 16

/-- The single-channel fixture selects block 0 on each logical rank. -/
structure Owner where
  rank : Rank
  warp : Reader
  deriving DecidableEq, Repr

def Owner.block (_ : Owner) : Nat := 0

def Owner.reader (o : Owner) : Reader := Fin.ofNat 8 (o.warp.val + o.block / 2)

/-- The peer with this RDMA source index and the CTA's local NVL index. -/
def Owner.senderRank (o : Owner) (src : Source) : Rank :=
  ⟨src.val * 8 + o.rank.val % 8, by
    have := src.isLt
    have := Nat.mod_lt o.rank.val (by decide : 0 < 8)
    omega⟩

structure ReportAddress where
  rank : Rank
  block : Nat
  row : Reader
  column : Source
  deriving DecidableEq, Repr

def Owner.report (o : Owner) (src : Source) : ReportAddress :=
  ⟨o.rank, o.block, o.reader, src⟩

theorem Owner.report_eq_iff {o : Owner} {a b : Source} : o.report a = o.report b ↔ a = b := by
  constructor
  · exact congrArg ReportAddress.column
  · intro h
    rw [h]

/-- Four words loaded by the participant source lane from RDMA channel metadata. -/
structure PrefixWords where
  nvlStart : Int
  nvlEnd : Int
  rdmaStart : Int
  rdmaEnd : Int
  deriving DecidableEq, Repr

def decodePrefix (word : Int) : Int := -word - 1

def PrefixWords.remaining (p : PrefixWords) : Int :=
  decodePrefix p.rdmaEnd - decodePrefix p.rdmaStart

def PrefixWords.ready (p : PrefixWords) : Prop :=
  p.nvlStart < 0 ∧ p.nvlEnd < 0 ∧ p.rdmaStart < 0 ∧ p.rdmaEnd < 0 ∧
    decodePrefix p.nvlStart ≤ decodePrefix p.nvlEnd ∧ 0 ≤ p.remaining

instance (p : PrefixWords) : Decidable p.ready := by
  unfold PrefixWords.ready
  infer_instance

/-- Ordinal order is the list order, after sender-side filtering by domain. -/
structure RecordImage where
  source : Source
  token : Nat
  mask : Nat
  deriving DecidableEq, Repr

/-- Numeric operands read from the restricted, source-checked CUDA shapes. -/
structure Program where
  unusedLaneRemaining : Int
  rdmaHeadInit : Nat
  rdmaTailInit : Nat
  nvlHeadInit : Nat
  nvlTailInit : Nat
  reportInit : Nat
  retiredInit : Bool
  sourceAdvance : Nat
  debit : Int
  cutAdvance : Nat
  deriving DecidableEq, Repr

structure Inputs where
  owner : Owner
  metadata : Source → PrefixWords
  records : Source → List RecordImage
  rdmaCapacity : Nat
  nvlCapacity : Nat
  nvlChunk : Nat

def Inputs.total (cfg : Inputs) (src : Source) : Nat :=
  (cfg.metadata src).remaining.toNat

def Inputs.wellFormed (cfg : Inputs) : Prop :=
  0 < cfg.rdmaCapacity ∧ 0 < cfg.nvlChunk ∧ cfg.nvlChunk ≤ cfg.nvlCapacity ∧
    ∀ src, (cfg.metadata src).ready ∧ (cfg.records src).length = cfg.total src

def Inputs.mask (cfg : Inputs) (src : Source) (ordinal : Nat) : Nat :=
  ((cfg.records src)[ordinal]?.map RecordImage.mask).getD 0

def Inputs.routed (cfg : Inputs) (src : Source) (ordinal : Nat) : Bool :=
  (cfg.mask src ordinal).testBit cfg.owner.reader.val

def Inputs.skipOnly (cfg : Inputs) : Prop :=
  ∀ src ordinal, ordinal < cfg.total src → cfg.routed src ordinal = false

end N9.ForwarderBatch
