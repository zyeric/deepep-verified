import JointReceiver

namespace JointReceiver.Fixture

/-- Pinned full invocation from `../execution.json`. `Projection.lean`
compares the derived streams and all 16 host prefix/output mappings. -/
def routes (src dst : Fin 2) : List Nat :=
  if src = 0 then
    if dst = 0 then [129, 1, 128, 129, 0, 129, 1, 128, 129]
    else [129, 128, 1, 0, 129, 1, 129, 128, 129]
  else
    if dst = 0 then [128, 129, 1, 0, 129, 128, 129, 1, 129]
    else [1, 129, 128, 129, 1, 0, 128, 129, 129]

def sourceRank (src : Fin 2) : Nat := src.val * 8
def destinationRank (dst : Fin 2) (reader : Fin 8) : Nat := dst.val * 8 + reader.val

def tokenMask (src dst : Fin 2) (token : Nat) : Nat := (routes src dst).getD token 0

def routedTokens (src dst : Fin 2) : List Nat :=
  (List.range 9).filter fun token => tokenMask src dst token != 0

def routedRecords (src dst : Fin 2) : List Image :=
  (routedTokens src dst).zipIdx.map fun (token, ordinal) =>
    ⟨src, token, tokenMask src dst token, ordinal⟩

def config (dst : Fin 2) (reader : Fin 8) : Inputs :=
  ⟨routedRecords 0 dst, routedRecords 1 dst, reader.val, 4, 4⟩

theorem tag_and_ordinal {src dst : Fin 2} {q : Nat} {img : Image}
    (found : (routedRecords src dst)[q]? = some img) : img.source = src ∧ img.ordinal = q := by
  rw [routedRecords, List.getElem?_map, List.getElem?_zipIdx] at found
  cases h : (routedTokens src dst)[q]? with
  | none => simp [h] at found
  | some token => simp [h] at found; simp [← found]

theorem well_formed (dst : Fin 2) (reader : Fin 8) : (config dst reader).WellFormed := by
  refine ⟨by decide +revert, by decide +revert, ?_⟩
  intro src q img h
  rcases source_cases src with rfl | rfl
  · simp [config, Inputs.stream] at h
    exact tag_and_ordinal h
  · simp [config, Inputs.stream] at h
    exact tag_and_ordinal h

/-- CUDA receives rank prefixes for every logical rank. Only ranks 0 and 8
are active in this launch. The one channel starts at offset zero. -/
def hostPrefix (dst : Fin 2) (reader : Fin 8) (rank : Nat) : Nat :=
  ((orderedOutput (config dst reader).wanted).filter fun img => sourceRank img.source ≤ rank).length

def physicalOutput (dst : Fin 2) (reader : Fin 8) : List (Nat × Nat) :=
  (orderedOutput (config dst reader).wanted).map fun img => (sourceRank img.source, img.token)

/-- The pinned non-cached receiver starts each source lane at the prior
logical rank prefix plus the channel start. In this one-channel fixture the
channel start is zero, and source-NVL path zero gives rank `src * 8`. -/
def cudaInitialBase (dst : Fin 2) (reader : Fin 8) (source : Fin 2) : Nat :=
  if sourceRank source = 0 then 0 else hostPrefix dst reader (sourceRank source - 1)

theorem lane_base_matches_rank_prefix (dst : Fin 2) (reader : Fin 8) (source : Fin 2) :
    rowStart (config dst reader).wanted source = cudaInitialBase dst reader source := by
  exact (by decide : ∀ (dst : Fin 2) (reader : Fin 8) (source : Fin 2),
    rowStart (config dst reader).wanted source = cudaInitialBase dst reader source) dst reader source

def receiverTarget (warp : Nat) : Nat := (warp - 7) % 8

theorem input_path_roles :
    receiverTarget 15 = 0 ∧ ∀ warp : Fin 8,
      warp.val + 8 ≠ 15 → receiverTarget (warp.val + 8) ≠ 0 := by decide

theorem inactive_receivers (dst : Fin 2) (reader : Fin 8) :
    reader ≠ 0 → reader ≠ 7 → (config dst reader).total = 0 := by decide +revert

theorem full_receiver_placement {s : JointState}
    (reachable : CommVerify.Reachable (JointState.Transition config) (JointState.initial config) s) :
    ∀ dst reader,
      (∀ entry ∈ (s dst reader).receiver.book.entries,
        (orderedOutput (config dst reader).wanted)[entry.2]? = some entry.1) ∧
      ((s dst reader).receiver.book.entries.map Prod.snd).Nodup ∧
      (∀ (row : Nat) (img : Image), (s dst reader).receiver.output[row]? = some (some img) →
        (orderedOutput (config dst reader).wanted)[row]? = some img) :=
  JointState.all_receiver_placements well_formed reachable

theorem full_ready_output {s : JointState}
    (reachable : CommVerify.Reachable (JointState.Transition config) (JointState.initial config) s) :
    ∀ dst reader, (s dst reader).receiver.ready = true →
      (s dst reader).receiver.output = (orderedOutput (config dst reader).wanted).map some ∧
      ((s dst reader).receiver.book.entries.map Prod.snd).Nodup :=
  JointState.all_ready_outputs well_formed reachable

#assert_proof_axioms tag_and_ordinal
#assert_proof_axioms lane_base_matches_rank_prefix
#assert_proof_axioms inactive_receivers
#assert_proof_axioms full_receiver_placement
#assert_proof_axioms full_ready_output

end JointReceiver.Fixture
