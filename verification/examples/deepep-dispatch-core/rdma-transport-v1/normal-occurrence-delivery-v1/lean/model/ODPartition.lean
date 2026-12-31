import ODSpec

/-!
The search is executable and may return its default on uncovered IDs.
All inversion statements below are restricted to covered inputs.
-/
namespace Q1.OccurrenceDelivery

variable {b : Batch} {l : Layout} {p : Tok} {k : Pos} {z : Dest} {e : Nat}

theorem Partition.mem_destinations (z : Dest) : z ∈ destinations :=
  List.mem_flatMap.mpr ⟨z.1, List.mem_finRange _,
    List.mem_map.mpr ⟨z.2, List.mem_finRange _, rfl⟩⟩

theorem Partition.find_of_unique (hit : Owns l z e)
    (uniq : ∀ y, Owns l y e → y = z) :
    destinations.find? (fun y => decide (Owns l y e)) = some z := by
  cases h : destinations.find? (fun y => decide (Owns l y e)) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h) z (mem_destinations z) (decide_eq_true hit))
  | some y =>
    have passed := List.find?_some h
    exact congrArg some (uniq y (of_decide_eq_true passed))

theorem owner_of_unique (hit : Owns l z e) (uniq : ∀ y, Owns l y e → y = z) :
    owner l e = z := by
  unfold owner
  rw [Partition.find_of_unique hit uniq]
  rfl

/-- It suffices to cover exactly the nonpadding positions in this batch.
Neither a global matching nor an assumption about receive rows is used. -/
theorem routing (ok : Legal b) (small : Fits l)
    (part : ∀ p, InBatch b p → ∀ k, b.idx p k ≠ invalid →
      ∃ z, Owns l z (b.idx p k) ∧ ∀ y, Owns l y (b.idx p k) → y = z) :
    Routing b l := by
  refine ⟨ok, small, ?_⟩
  intro p hp k hk y
  obtain ⟨z, hz, only⟩ := part p hp k hk
  rw [owner_of_unique hz only]
  exact ⟨only y, fun eq => eq.symm ▸ hz⟩

theorem Partition.hit (route : Routing b l) (hp : InBatch b p) (hk : b.idx p k ≠ invalid) :
    Owns l (owner l (b.idx p k)) (b.idx p k) :=
  (route.exactOwner p hp k hk _).mpr rfl

theorem Partition.no_invalid (small : Fits l) (z : Dest) : ¬ Owns l z invalid := by
  intro hit
  have h := Nat.lt_trans hit.2 (small z)
  exact (by decide : ¬ invalid < 2147483648) h

theorem Partition.owns_iff (route : Routing b l) (hp : InBatch b p) :
    Owns l z (b.idx p k) ↔ b.idx p k ≠ invalid ∧ z = owner l (b.idx p k) := by
  constructor
  · intro h
    have valid : b.idx p k ≠ invalid := fun eq => no_invalid route.fits z (eq ▸ h)
    exact ⟨valid, (route.exactOwner p hp k valid z).mp h⟩
  · rintro ⟨valid, eq⟩
    exact (route.exactOwner p hp k valid z).mpr eq

theorem Partition.chosen_iff (route : Routing b l) :
    Chosen b l z p ↔ InBatch b p ∧ ∃ k, b.idx p k ≠ invalid ∧ z = owner l (b.idx p k) := by
  constructor
  · rintro ⟨hp, k, hit⟩
    exact ⟨hp, k, (owns_iff route hp).mp hit⟩
  · rintro ⟨hp, k, hit⟩
    exact ⟨hp, k, (owns_iff route hp).mpr hit⟩

theorem Partition.mem_tokens : p ∈ tokens b ↔ InBatch b p := by
  constructor
  · intro hp
    obtain ⟨s, _, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mp ht
  · intro h
    exact List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _,
      List.mem_map.mpr ⟨p.2, List.mem_range.mpr h, rfl⟩⟩

/-- A member of sent has a genuine in-batch source and its original position.
This assertion alone does not establish a list permutation or multiplicities. -/
theorem Partition.mem_sent {x : Entry} :
    x ∈ sent b ↔ InBatch b x.tok ∧ b.idx x.tok x.pos ≠ invalid ∧
      x.expert = b.idx x.tok x.pos ∧ x.weightBits = b.weightBits x.tok x.pos := by
  constructor
  · intro h
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨k, _, hx⟩ := List.mem_filterMap.mp hm
    unfold sendAt at hx
    split at hx
    · contradiction
    · rename_i valid
      cases Option.some.inj hx
      exact ⟨mem_tokens.mp hp, valid, rfl, rfl⟩
  · rintro ⟨hp, valid, he, hw⟩
    refine List.mem_flatMap.mpr ⟨x.tok, mem_tokens.mpr hp, ?_⟩
    refine List.mem_filterMap.mpr ⟨x.pos, List.mem_finRange _, ?_⟩
    unfold sendAt
    rw [ite_eq_right valid, ← he, ← hw]

theorem Partition.sent_owner (route : Routing b l) {x : Entry} (hx : x ∈ sent b) :
    Owns l (owner l x.expert) x.expert := by
  obtain ⟨hp, valid, he, _⟩ := mem_sent.mp hx
  rw [he]
  exact hit route hp valid

theorem Partition.local_bounds (route : Routing b l) {x : Entry} (hx : x ∈ sent b) :
    (encode l x).localExpert < l.width (encode l x).dst ∧
    (encode l x).localExpert < 2147483648 ∧
    (encode l x).weightBits < 4294967296 := by
  obtain ⟨hp, _, _, hw⟩ := mem_sent.mp hx
  have small := route.fits (owner l x.expert)
  obtain ⟨lower, upper⟩ := sent_owner route hx
  change x.expert - l.lo (owner l x.expert) < l.width (owner l x.expert) ∧
    x.expert - l.lo (owner l x.expert) < 2147483648 ∧ x.weightBits < 4294967296
  rw [hw]
  exact ⟨by omega, by omega, (route.legal _ hp _).2⟩

theorem leftInv (route : Routing b l) : ∀ x ∈ sent b, decode l (encode l x) = x := by
  intro x hx
  have lower := (Partition.sent_owner route hx).1
  unfold decode encode
  simp only [Nat.add_sub_of_le lower]

theorem inverse (route : Routing b l) :
    ∀ x ∈ validSent b, recover l (dispatch l x) = x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact congrArg Entry.erase (leftInv route y hy)

#print axioms routing
#print axioms Partition.local_bounds
#print axioms leftInv
#print axioms inverse

end Q1.OccurrenceDelivery
