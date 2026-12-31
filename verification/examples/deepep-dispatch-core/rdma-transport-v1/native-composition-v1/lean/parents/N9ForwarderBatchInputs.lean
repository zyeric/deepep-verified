import ForwarderBatchTypes

namespace N9.ForwarderBatch

/-- Lowered from the two token-checked copies of the normal source path. -/
def program : Program where
  unusedLaneRemaining := 0
  rdmaHeadInit := 0
  rdmaTailInit := 0
  nvlHeadInit := 0
  nvlTailInit := 0
  sourceAdvance := 1
  debit := 1
  cutAdvance := 1
  reportInit := 0
  retiredInit := false

def fixtureRecords : Rank → Source → List RecordImage
  | 0, 0 => [⟨0, 0, 129⟩, ⟨0, 1, 1⟩, ⟨0, 2, 128⟩, ⟨0, 3, 129⟩, ⟨0, 5, 129⟩, ⟨0, 6, 1⟩, ⟨0, 7, 128⟩, ⟨0, 8, 129⟩]
  | 0, 1 => [⟨1, 0, 128⟩, ⟨1, 1, 129⟩, ⟨1, 2, 1⟩, ⟨1, 4, 129⟩, ⟨1, 5, 128⟩, ⟨1, 6, 129⟩, ⟨1, 7, 1⟩, ⟨1, 8, 129⟩]
  | 8, 0 => [⟨0, 0, 129⟩, ⟨0, 1, 128⟩, ⟨0, 2, 1⟩, ⟨0, 4, 129⟩, ⟨0, 5, 1⟩, ⟨0, 6, 129⟩, ⟨0, 7, 128⟩, ⟨0, 8, 129⟩]
  | 8, 1 => [⟨1, 0, 1⟩, ⟨1, 1, 129⟩, ⟨1, 2, 128⟩, ⟨1, 3, 129⟩, ⟨1, 4, 1⟩, ⟨1, 6, 128⟩, ⟨1, 7, 129⟩, ⟨1, 8, 129⟩]
  | _, _ => []

private def encode (count : Nat) : Int := -(count : Int) - 1

def fixtureMetadata : Rank → Source → Reader → PrefixWords
  | 0, 0, reader => ⟨-1, encode (([6, 0, 0, 0, 0, 0, 0, 6] : List Nat)[reader.val]?.getD 0), -1, encode 8⟩
  | 0, 1, reader => ⟨-1, encode (([6, 0, 0, 0, 0, 0, 0, 6] : List Nat)[reader.val]?.getD 0), -1, encode 8⟩
  | 8, 0, reader => ⟨-1, encode (([6, 0, 0, 0, 0, 0, 0, 6] : List Nat)[reader.val]?.getD 0), -1, encode 8⟩
  | 8, 1, reader => ⟨-1, encode (([6, 0, 0, 0, 0, 0, 0, 6] : List Nat)[reader.val]?.getD 0), -1, encode 8⟩
  | _, _, _ => ⟨-1, -1, -1, -1⟩

def fixture (owner : Owner) : Inputs :=
  { owner := owner
    metadata := fun src => fixtureMetadata owner.rank src owner.reader
    records := fixtureRecords owner.rank
    rdmaCapacity := 4
    nvlCapacity := 4
    nvlChunk := 2 }

end N9.ForwarderBatch
