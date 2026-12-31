import ReceiverPipeline

namespace JointReceiver

/-- The two symbolic payload components are uniquely represented by `source`
and `token`; the metadata tuple also carries the mask and dense RDMA ordinal.
The dense ordinal occupies no field in CUDA's two-int SourceMeta. -/
structure Image where
  source : Fin 2
  token : Nat
  mask : Nat
  ordinal : Nat
  deriving Repr, DecidableEq

def fromSource (source : Fin 2) (images : List Image) : List Image :=
  images.filter fun img => img.source == source

def SourcesPrefix (seen : List Image) (wanted : Fin 2 → List Image) : Prop :=
  ∀ source, fromSource source seen <+: wanted source

def orderedOutput (wanted : Fin 2 → List Image) : List Image :=
  wanted 0 ++ wanted 1

def rowStart (wanted : Fin 2 → List Image) (source : Fin 2) : Nat :=
  if source = 0 then 0 else (wanted 0).length

theorem source_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  exact (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) s

theorem prefix_lookup {a b : List α} (pref : a <+: b) {q : Nat} (inside : q < a.length) :
    a[q]? = b[q]? := by
  obtain ⟨suffix, rfl⟩ := pref
  rw [List.getElem?_append_left inside]

theorem prefix_append_lookup {a b : List α} {x : α} (pref : a ++ [x] <+: b) :
    b[a.length]? = some x := by
  rw [← prefix_lookup pref (by simp)]
  simp

theorem sourcesPrefix_pre {a b : List Image} {wanted : Fin 2 → List Image}
    (pre : a <+: b) (safe : SourcesPrefix b wanted) : SourcesPrefix a wanted :=
  fun source => (pre.filter _).trans (safe source)

theorem source_count (images : List Image) :
    (fromSource 0 images).length + (fromSource 1 images).length = images.length := by
  induction images with
  | nil => rfl
  | cons first rest ih =>
    rcases source_cases first.source with zero | one
    · simp [fromSource, zero] at ih ⊢
      omega
    · simp [fromSource, one] at ih ⊢
      omega

abbrev Lanes := Nat × Nat

namespace Lanes
def get (pair : Lanes) (source : Fin 2) : Nat :=
  if source = 0 then pair.1 else pair.2

def set (pair : Lanes) (source : Fin 2) (value : Nat) : Lanes :=
  if source = 0 then (value, pair.2) else (pair.1, value)

@[simp] theorem get_set (pair : Lanes) (s t : Fin 2) (value : Nat) :
    (pair.set s value).get t = (if t = s then value else pair.get t) := by
  rcases source_cases s with rfl | rfl <;>
    rcases source_cases t with rfl | rfl <;>
    simp [get, set, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]

@[simp] theorem get_zero (pair : Lanes) : pair.get 0 = pair.1 := by simp [get]
@[simp] theorem get_one (pair : Lanes) : pair.get 1 = pair.2 := by
  simp [get, show (1 : Fin 2) ≠ 0 by decide]
end Lanes

inductive PlaceMode where
  | good | wrongSourceTag | sharedCursor | inputOrdinal
  deriving Repr, DecidableEq

structure Book where
  cursors : Lanes := (0, 0)
  entries : List (Image × Nat) := []
  deriving Repr, DecidableEq

namespace Book

def images (b : Book) : List Image := b.entries.map Prod.fst

def note (b : Book) (wanted : Fin 2 → List Image) (mode : PlaceMode) (img : Image) : Book :=
  let source := if mode = .wrongSourceTag then (img.source + 1) else img.source
  let fromLane := if mode = .sharedCursor then 0 else source
  let within := if mode = .inputOrdinal then img.ordinal else b.cursors.get fromLane
  let row := rowStart wanted source + within
  { cursors := b.cursors.set fromLane (b.cursors.get fromLane + 1),
    entries := b.entries ++ [(img, row)] }

def covered (b : Book) (wanted : Fin 2 → List Image) (pos : Nat) : Prop :=
  pos < b.cursors.get 0 ∨
  (wanted 0).length ≤ pos ∧ pos < (wanted 0).length + b.cursors.get 1

structure Sound (b : Book) (wanted : Fin 2 → List Image) : Prop where
  counts : ∀ src, b.cursors.get src = (fromSource src b.images).length
  bounds : ∀ src, b.cursors.get src ≤ (wanted src).length
  placed : ∀ e ∈ b.entries, (orderedOutput wanted)[e.2]? = some e.1
  unique : (b.entries.map Prod.snd).Nodup
  cover : ∀ pos, pos ∈ b.entries.map Prod.snd ↔ b.covered wanted pos

theorem initial_sound (wanted : Fin 2 → List Image) : Sound {} wanted := by
  constructor <;> simp [images, fromSource, Lanes.get, covered]

theorem note_images (b : Book) (wanted : Fin 2 → List Image) (mode : PlaceMode) (img : Image) :
    (b.note wanted mode img).images = b.images ++ [img] := by simp [images, note]

theorem note_entries (b : Book) (wanted : Fin 2 → List Image) (img : Image) :
    (b.note wanted .good img).entries =
      b.entries ++ [(img, rowStart wanted img.source + b.cursors.get img.source)] := by
  simp [note]

theorem note_cursor (b : Book) (wanted : Fin 2 → List Image) (img : Image) (src : Fin 2) :
    (b.note wanted .good img).cursors.get src =
      if src = img.source then b.cursors.get img.source + 1 else b.cursors.get src := by
  simp [note]

theorem note_sound {b : Book} {wanted : Fin 2 → List Image} {img : Image}
    (sound : b.Sound wanted) (pref : SourcesPrefix (b.images ++ [img]) wanted) :
    (b.note wanted .good img).Sound wanted := by
  let row := rowStart wanted img.source + b.cursors.get img.source
  have own : fromSource img.source (b.images ++ [img]) =
        fromSource img.source b.images ++ [img] := by simp [fromSource]
  have ownPrefix := pref img.source
  rw [own] at ownPrefix
  have found : (wanted img.source)[b.cursors.get img.source]? = some img := by
    rw [sound.counts]
    exact prefix_append_lookup ownPrefix
  have low := sound.bounds 0
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have placement : (orderedOutput wanted)[row]? = some img := by
    rcases source_cases img.source with zero | one
    · simp only [row, zero, orderedOutput, rowStart, Lanes.get_zero, ite_true, Nat.zero_add, eq_self]
      rw [List.getElem?_append_left (show b.cursors.1 < (wanted 0).length by simpa [zero] using inside)]
      simpa [zero] using found
    · have afterLeft : (wanted 0).length ≤ (wanted 0).length + b.cursors.2 := by omega
      simp only [row, one, orderedOutput, rowStart, Lanes.get_one,
        ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), List.getElem?_append_right afterLeft,
        Nat.add_sub_cancel_left]
      simpa [one] using found
  have notCovered : ¬b.covered wanted row := by
    rcases source_cases img.source with zero | one
    · simp [covered, row, zero, rowStart] at inside ⊢
      omega
    · simp [covered, row, one, rowStart] at low ⊢
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro src
    rw [note_cursor, note_images]
    by_cases same : src = img.source
    · subst src
      simp [own, sound.counts]
    · have untouched : fromSource src (b.images ++ [img]) = fromSource src b.images := by
        simp [fromSource, Ne.symm same]
      rw [untouched, ite_eq_right same]
      exact sound.counts src
  · intro src
    rw [note_cursor]
    by_cases same : src = img.source
    · subst src
      simp only [ite_true, eq_self]
      omega
    · rw [ite_eq_right same]
      exact sound.bounds src
  · intro e present
    rw [note_entries, List.mem_append] at present
    rcases present with old | justAdded
    · exact sound.placed e old
    · simp at justAdded
      subst e
      exact placement
  · rw [note_entries, List.map_append, List.nodup_append]
    refine ⟨sound.unique, by simp, ?_⟩
    intro other old new hNew eq
    have eqRow : new = row := by simpa [row] using hNew
    exact notCovered ((eq.trans eqRow) ▸ (sound.cover other).mp old)
  · intro pos
    rw [note_entries, List.map_append, List.mem_append, sound.cover]
    simp only [List.map_cons, List.map_nil, List.mem_singleton, covered, note_cursor]
    rcases source_cases img.source with zero | one
    · simp [zero, rowStart]
      omega
    · simp [one, rowStart]
      omega

theorem Sound.length_bound {b : Book} {wanted : Fin 2 → List Image} (safe : b.Sound wanted) :
    b.entries.length ≤ (orderedOutput wanted).length := by
  have count := source_count b.images
  rw [← safe.counts 0, ← safe.counts 1] at count
  have first := safe.bounds 0
  have second := safe.bounds 1
  simp [images, orderedOutput] at count first second ⊢
  omega

theorem covers_complete {b : Book} {wanted : Fin 2 → List Image} (safe : b.Sound wanted)
    (full : b.entries.length = (orderedOutput wanted).length) :
    ∀ pos, pos < (orderedOutput wanted).length → pos ∈ b.entries.map Prod.snd := by
  intro pos inside
  have both := source_count b.images
  rw [← safe.counts 0, ← safe.counts 1] at both
  have lo := safe.bounds 0
  have hi := safe.bounds 1
  simp [orderedOutput, images] at full inside both
  have zero : b.cursors.get 0 = (wanted 0).length := by simp at *; omega
  have one : b.cursors.get 1 = (wanted 1).length := by simp at *; omega
  rw [safe.cover, covered, zero, one]
  omega

end Book

#assert_proof_axioms sourcesPrefix_pre
#assert_proof_axioms Book.note_sound
#assert_proof_axioms Book.covers_complete

end JointReceiver
