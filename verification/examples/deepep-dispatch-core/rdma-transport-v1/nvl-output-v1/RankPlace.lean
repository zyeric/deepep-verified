import Stream
import DeviceRows

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl

-- For one destination, NVL source lane and channel, the two RDMA sources
-- share an NVL queue. Its position j counts hits from BOTH sources. A row
-- cursor advances only on hits from its own source (internode.cu:877–940).
-- base includes the global rank prefix and that source's channel start.
def place (base : Fin 2 → Nat) (jobs : List (Fin 2 × Nat)) (j : Nat) : Nat :=
  let s := (jobs[j]?.getD (0,0)).1
  base s + (Device.selected s (jobs.take j)).length

def Split (base : Fin 2 → Nat) (jobs : List (Fin 2 × Nat)) : Prop :=
  base 0 + (Device.selected 0 jobs).length ≤ base 1

instance (base : Fin 2 → Nat) (jobs : List (Fin 2 × Nat)) : Decidable (Split base jobs) :=
  by unfold Split; infer_instance

-- The index is the broadcast before the increment. The tag is a physical
-- source-domain word. Its relation to the job is proved at the read site.
structure Cursor (base : Fin 2 → Nat) (jobs : List (Fin 2 × Nat))
    (tag row : Nat → Nat) where
  offset : Nat → Fin 2 → Nat
  init : offset 0 = base
  broadcast : ∀ j, j < jobs.length → ∀ s : Fin 2, tag j = s.val → row j = offset j s
  advance : ∀ j, j < jobs.length → ∀ s : Fin 2,
    offset (j+1) s = offset j s + if tag j = s.val then 1 else 0

variable {base : Fin 2 → Nat} {jobs : List (Fin 2 × Nat)} {tag row : Nat → Nat}
  {i j : Nat}

theorem place_eq (base : Fin 2 → Nat) (h : j < jobs.length) :
    place base jobs j = base jobs[j].1 + (Device.selected jobs[j].1 (jobs.take j)).length := by
  simp [place,List.getElem?_eq_getElem h]

theorem Cursor.offset_eq (c : Cursor base jobs tag row)
    (correct : ∀ j (_ : j < jobs.length), tag j = jobs[j].1.val)
    (j : Nat) (h : j ≤ jobs.length) (s : Fin 2) :
    c.offset j s = base s + (Device.selected s (jobs.take j)).length := by
  induction j with
  | zero => simp [c.init,Device.selected]
  | succ j ih =>
    have inside : j < jobs.length := h
    rw [c.advance j inside,ih (Nat.le_of_lt inside),correct j inside,
        List.take_succ_eq_append_getElem inside]
    simp only [Device.selected,List.filter_append]
    by_cases eq : jobs[j].1 = s
    · simp [eq,Nat.add_assoc]
    · have ne : jobs[j].1.val ≠ s.val := fun e => eq (Fin.ext e)
      simp [ne,eq]

theorem Cursor.placed (c : Cursor base jobs tag row)
    (correct : ∀ j (_ : j < jobs.length), tag j = jobs[j].1.val)
    (j : Nat) (h : j < jobs.length) : row j = place base jobs j := by
  rw [c.broadcast j h _ (correct j h),c.offset_eq correct j (Nat.le_of_lt h),place_eq base h]

-- Counting only prior hits identifies the next ticket in the projection.
-- This claim needs neither contiguous bases nor a fixed merge schedule.
theorem ticket_at (h : j < jobs.length) :
    (Device.selected jobs[j].1 jobs)[(Device.selected jobs[j].1 (jobs.take j)).length]? =
      some jobs[j].2 := by
  have split : Device.selected jobs[j].1 jobs =
      Device.selected jobs[j].1 (jobs.take j) ++
      jobs[j].2 :: Device.selected jobs[j].1 (jobs.drop (j+1)) := by
    have append : ∀ a b : List (Fin 2 × Nat), Device.selected jobs[j].1 (a ++ b) =
        Device.selected jobs[j].1 a ++ Device.selected jobs[j].1 b :=
      by intros; simp [Device.selected,List.filter_append]
    have parts := append (jobs.take j) (jobs.drop j)
    rw [List.take_append_drop,List.drop_eq_getElem_cons h] at parts
    simp only [Device.selected,List.filter_cons] at parts
    simpa [Device.selected] using parts
  rw [split,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]

theorem place_bounds (base : Fin 2 → Nat) (h : j < jobs.length) :
    base jobs[j].1 ≤ place base jobs j ∧
      place base jobs j < base jobs[j].1 + (Device.selected jobs[j].1 jobs).length := by
  rw [place_eq base h]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp (ticket_at h)).choose _⟩

theorem place_strict (base : Fin 2 → Nat) (hi : i < jobs.length) (hj : j < jobs.length)
    (lt : i < j) (same : jobs[i].1 = jobs[j].1) :
    place base jobs i < place base jobs j := by
  have inside : i < (jobs.take j).length := by rwa [List.length_take_of_le (Nat.le_of_lt hj)]
  have bound := (List.getElem?_eq_some_iff.mp (ticket_at inside)).choose
  rw [List.getElem_take,List.take_take,Nat.min_eq_left (Nat.le_of_lt lt),same] at bound
  rw [place_eq base hi,place_eq base hj,same]
  exact Nat.add_lt_add_left bound _

theorem place_unique (sep : Split base jobs)
    (hi : i < jobs.length) (hj : j < jobs.length)
    (eq : place base jobs i = place base jobs j) : i = j := by
  have same : jobs[i].1 = jobs[j].1 := by
    have li := place_bounds base hi
    have lj := place_bounds base hj
    have two : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
    unfold Split at sep
    rcases two jobs[i].1 with e | e <;> rcases two jobs[j].1 with f | f <;>
      rw [e] at li ⊢ <;> rw [f] at lj ⊢ <;> first | rfl | omega
  rcases Nat.lt_trichotomy i j with lt | done | gt
  · exact False.elim ((Nat.ne_of_lt (place_strict base hi hj lt same)) eq)
  · exact done
  · exact False.elim ((Nat.ne_of_lt (place_strict base hj hi gt same.symm)) eq.symm)

-- Coverage and source-local order are sufficient to recover the original
-- q sequence without trusting an externally supplied index. The jobs list
-- can interleave either source at any point.
variable {E : Type} {e : CommVerify.EventGraph.Execution E Nat}
  {offers : Fin 2 → Peer → Offers} {atPC : Fin 2 → Peer → Lane → Nat → E}

theorem source_order (L : Ledger e offers atPC) (r : Peer) (s : Fin 2) :
    Device.selected s (L.jobs r) = Device.routed (traces (offers s r) 0).flatten := by
  have sorted : (Device.selected s (L.jobs r)).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_filter.mpr
    exact (L.ordered r).imp fun h a b => h ((beq_iff_eq.mp a).trans (beq_iff_eq.mp b).symm)
  have routed := Device.increasing (traces (offers s r) 0).flatten
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ a b => by omega) sorted routed ?_
  apply (List.perm_ext_iff_of_nodup (sorted.imp (fun lt => Nat.ne_of_lt lt))
    (routed.imp (fun lt => Nat.ne_of_lt lt))).mpr
  intro q
  rw [Device.selected_iff,Device.routed_iff,L.covered]

theorem place_routed (L : Ledger e offers atPC) (r : Peer) (base : Fin 2 → Nat)
    (h : j < (L.jobs r).length) :
    let z := (L.jobs r)[j]
    place base (L.jobs r) j =
      base z.1 + (Device.routed (traces (offers z.1 r) 0).flatten).idxOf z.2 := by
  intro z
  have ti := ticket_at h
  change (Device.selected z.1 (L.jobs r))[(Device.selected z.1 ((L.jobs r).take j)).length]? =
    some z.2 at ti
  rw [source_order L r z.1] at ti
  obtain ⟨bound,ticket⟩ := List.getElem?_eq_some_iff.mp ti
  have uniq : (Device.routed (traces (offers z.1 r) 0).flatten).Nodup :=
    (Device.increasing _).imp fun lt => Nat.ne_of_lt lt
  have pos := uniq.idxOf_getElem _ bound
  rw [ticket] at pos
  rw [pos,place_eq base h]

#assert_proof_axioms place_eq
#assert_proof_axioms Cursor.offset_eq
#assert_proof_axioms Cursor.placed
#assert_proof_axioms ticket_at
#assert_proof_axioms place_bounds
#assert_proof_axioms place_strict
#assert_proof_axioms place_unique
#assert_proof_axioms source_order
#assert_proof_axioms place_routed

namespace PlaceExample

-- A and B land in separate intervals with a gap (other channels).
-- The fifth position wraps the NVL slot of position zero.
def merged : List (Fin 2 × Nat) := [(1,0),(0,1),(1,4),(1,7),(0,9)]
def bases (s : Fin 2) : Nat := if s = 0 then 10 else 20
def seen (k : Nat) : Nat := if k = 1 ∨ k = 4 then 0 else 1

def reg (tags : Nat → Nat) : Nat → Fin 2 → Nat
  | 0, s => bases s
  | k+1, s => reg tags k s + if tags k = s.val then 1 else 0

def pick (tags : Nat → Nat) (k : Nat) := reg tags k (Fin.ofNat 2 (tags k))

def cursor (tags : Nat → Nat) : Cursor bases merged tags (pick tags) where
  offset := reg tags
  init := rfl
  broadcast k _ s t := by
    unfold pick
    rw [t,show Fin.ofNat 2 s.val = s from Fin.ext (Nat.mod_eq_of_lt s.isLt)]
  advance _ _ _ := rfl

theorem exampleRun : Split bases merged ∧
    ∀ k : Fin merged.length, pick seen k = place bases merged k := by
  have seenJob : ∀ k : Fin merged.length, seen k = merged[k].1.val := by decide +kernel
  exact ⟨by decide +kernel,fun k => (cursor seen).placed
    (fun j h => seenJob ⟨j,h⟩) k k.isLt⟩

-- An old source selector on the wrapped slot changes the written row.
theorem stale :
    let old := fun k => if k = 4 then seen 0 else seen k
    pick old 4 = 23 ∧ place bases merged 4 = 11 ∧ pick old 4 ≠ place bases merged 4 :=
  by decide +kernel

theorem overlap :
    let bad := fun s : Fin 2 => 10 + s.val
    ¬ Split bad merged ∧ place bad merged 0 = place bad merged 4 := by decide +kernel

#assert_proof_axioms exampleRun
#assert_proof_axioms stale
#assert_proof_axioms overlap
end PlaceExample
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
