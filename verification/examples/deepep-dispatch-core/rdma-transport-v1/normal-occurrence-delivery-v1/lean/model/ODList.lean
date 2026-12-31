import Init

/-!
Count occurrences before an arbitrary, possibly many-to-one projection.
The keys identify positions within this batch only. Entries coming from
different positions may have identical observable data.
-/
namespace Q1.OccurrenceDelivery.ListProofs
universe u v w
variable {α : Type u} {β : Type v} {κ : Type w}

/-- The option test can discard any positions. A retained item identifies
    its own position even when its payload is equal to another payload. -/
theorem positions {n : Nat} (cell : Fin n → Option α)
    (atMost : ∀ i j x, cell i = some x → cell j = some x → i = j) :
    ((List.finRange n).filterMap cell).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  refine List.Pairwise.imp ?_ (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n))
  intro i j ne x hx y hy eq
  subst y
  exact ne (atMost i j x hx hy)

/-- Local uniqueness within a block plus disjointness *only for present
    blocks* suffices. Empty blocks can repeat as lists of entries. -/
theorem blocks {rows : List α} (cells : α → List β)
    (distinct : rows.Nodup)
    (inside : ∀ r ∈ rows, (cells r).Nodup)
    (separate : ∀ a ∈ rows, ∀ b ∈ rows, ∀ x, x ∈ cells a → x ∈ cells b → a = b) :
    (rows.flatMap cells).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨inside, List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp distinct)⟩
  intro a b ha hb ne x hx y hy eq
  subst y
  exact ne (separate a ha b hb x hx hy)

theorem mapOn {xs : List α} (f : α → β) (unique : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp unique)
  intro a b ha hb ne eq
  exact ne (inj a ha b hb eq)


/-- Unique row identifiers are sufficient to rule out repeat enumeration
    of a whole row. Injectivity away from the batch is irrelevant. -/
theorem ofKeys {xs : List α} (key : α → κ) (d : (xs.map key).Nodup) : xs.Nodup :=
  List.Pairwise.of_map key (fun _ _ distinct same => distinct (congrArg key same)) d

/-- A unique position determines at most one retained cell. The whole cell
    need not be observable after projection. -/
theorem keepIndices {is : List α} (cell : α → Option β) (key : β → κ)
    (d : is.Nodup) (identify : ∀ i ∈ is, ∀ j ∈ is, ∀ x y,
      cell i = some x → cell j = some y → key x = key y → i = j) :
    ((is.filterMap cell).map key).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_filterMap]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp d)
  intro i j hi hj ne x hx y hy same
  exact ne (identify i hi j hj x y hx hy same)

/-- Lift row-local uniqueness to the whole batch using an explicit key
    for each emitted item. Only present rows and emitted items matter. -/
theorem joinKeys {rows : List α} (emit : α → List β) (key : β → κ)
    (d : rows.Nodup)
    (within : ∀ r ∈ rows, ((emit r).map key).Nodup)
    (split : ∀ a ∈ rows, ∀ b ∈ rows, ∀ x ∈ emit a, ∀ y ∈ emit b,
      key x = key y → a = b) :
    ((rows.flatMap emit).map key).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_flatMap]
  refine ⟨fun r hr => List.pairwise_map.mp (within r hr),?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp d)
  intro a b ha hb ne x hx y hy same
  exact ne (split a ha b hb x hx y hy same)

/-- Derive a permutation from the membership of *indexed* items and
    uniqueness of their keys in each list. -/
theorem indexed {xs ys : List α} (key : α → κ)
    (left : (xs.map key).Nodup) (right : (ys.map key).Nodup)
    (sameItems : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup (ofKeys key left) (ofKeys key right)).mpr sameItems

/-- Whichever observable a consumer chooses, the number of occurrences
    satisfying a predicate is preserved. No decidable equality on a
    model record is needed. -/
theorem countProjected {xs ys : List α} (p : xs.Perm ys)
    (forget : α → β) (test : β → Bool) :
    (xs.map forget).countP test = (ys.map forget).countP test :=
  (p.map forget).countP_eq test

/-- The decoder only has to undo the encoding on actual input entries. -/
theorem recover {xs : List α} {ys : List β} (send : α → β) (back : β → α)
    (left : ∀ a ∈ xs, back (send a) = a)
    (p : ys.Perm (xs.map send)) :
    (ys.map back).Perm xs ∧ ys.length = xs.length := by
  have fixed : xs.map (back ∘ send) = xs.map id := List.map_congr_left (fun a ha => left a ha)
  have perm := p.map back
  rw [List.map_map, fixed, List.map_id] at perm
  exact ⟨perm,p.length_eq.trans (List.length_map send)⟩

end Q1.OccurrenceDelivery.ListProofs
