import ODLayoutFits
import ODLayoutNotify
import ODLayoutExact
import ODLayoutBudget

/-!
Composition for one source call. The same four original ID words feed
the layout and both channels of the given launch. Computing a fresh
launch is an alternative when the caller has no prior mask or split.
Nothing in this file establishes that CUDA performed a particular read.
-/
namespace Q1.OccurrenceDelivery.LayoutSource.Original
open Q1.Progress (Launch)
open Q1.Progress.Output.DLayout (SharedInput)
open Flat (Raw Same staged)
open Channel (Consumes Split build)

variable {B : Launch} {u : SharedInput B} {raw : Raw} {total : Nat}

def Bound (u : SharedInput B) (raw : Raw) (total : Nat) : Prop :=
  Consumes (Model.batch u) raw total B

theorem from_bytes (p : Parameters u total) (h : Bound u raw total) : Generated u total :=
  ⟨p,Channel.Consumes.bound h⟩

/-- Split-independent. No host cap, divisibility or coverage assumption
is needed to identify a correct table. Width zero is allowed here. -/
theorem exact_conditions (h : Bound u raw total)
    (geometry : Model.layout u = uniformLayout (total/16))
    (small : total/16*16 < 2147483648) :
    u.Routed ∧ (Routing (Model.batch u) (Model.layout u) ↔ Covered (Model.batch u) (total/16)) := by
  constructor
  · intro s t ht d r
    rw [Channel.Consumes.bound h s t ht d]
    have bit := exact_mask (b := Model.batch u) (p := (s,t)) (Model.legal u) ht small (d,r)
    rw [← geometry] at bit
    exact bit.trans ⟨And.right,fun own => ⟨ht,own⟩⟩
  · rw [geometry]
    exact coverage_iff (Model.legal u) small

/-- The two computed rank counters from the producer. -/
def reported (u : SharedInput B) (raw : Raw) (total : Nat) (d : Fin 2) (r : Fin 8) : Nat :=
  rankReduction (staged (Model.batch u) raw) (total/16) d r 0 +
  rankReduction (staged (Model.batch u) raw) (total/16) d r 1

theorem reported_eq (same : Same (Model.batch u) raw) (total : Nat) (d : Fin 2) (r : Fin 8) :
    reported u raw total d r = selectedRows u total d r := by
  rw [reported,selectedRows,(Flat.counters same total 0 d r 0).1,(Flat.counters same total 1 d r 0).1]

theorem output_iff (h : Bound u raw total) :
    (∀ d, Q1.Progress.Output.Evening.Fits B d) ↔
      ∀ d r, reported u raw total d r ≤ 44739242 := by
  rw [fits_from_table (Channel.Consumes.bound h)]
  have same : Same (Model.batch u) raw := Channel.Consumes.ids h
  simp only [reported_eq same]

theorem from_world (h : Bound u raw total) (bs : Budget.World) (g : Budget.Group)
    (source : bs g = Model.batch u)
    (limit : ∀ d r, Budget.total (Budget.rows bs (total/16) d r) * 96 < 4294967296) :
    ∀ d, Q1.Progress.Output.Evening.Fits B d := by
  apply (fits_from_table (Channel.Consumes.bound h)).mpr
  intro d r
  have room := Budget.restrict_pair limit g d r
  rw [source] at room
  exact room

theorem metadata (h : Bound u raw total) (shape : Split B)
    (s : Src) (c d : Fin 2) (r : Fin 8) :
    Notify.written (Model.batch u) raw total s c d r = B.words c d r s :=
  Notify.words h shape s c d r

theorem fields (h : Bound u raw total) (shape : Split B)
    (s : Src) (c d : Fin 2) (r : Fin 8) :
    let get := Notify.laneValue (Model.batch u) raw total s c d
    let x := B.words c d r s
    get r.val = some x.nvlStart ∧ get (8+r.val) = some x.nvlEnd ∧
    get 16 = some x.rdmaStart ∧ get 17 = some x.rdmaEnd ∧
    ∀ l, 18 ≤ l → get l = none :=
  Notify.lanes h shape s c d r

/-- Construct the host split, both destination words and rank intervals
before selecting a Q1 trace. The old masks, cut and intervals are unused. -/
def assemble (u : SharedInput B) (raw : Raw) (total : Nat) :
    SharedInput (build (Model.batch u) raw total B.nvlLag) where
  data := u.data
  hidden := u.hidden
  top := u.top
  lo d r := (8*d.val+r.val)*(total/16)
  experts _ _ := total/16
  pad := u.pad

theorem unchanged (u : SharedInput B) (raw : Raw) (total : Nat) :
    Model.batch (assemble u raw total) = Model.batch u := rfl

theorem built (u : SharedInput B) (total : Nat) (same : Same (Model.batch u) raw) :
    Bound (assemble u raw total) raw total ∧ Split (build (Model.batch u) raw total B.nvlLag) :=
  Channel.built same total B.nvlLag

theorem assembled (u : SharedInput B) (same : Same (Model.batch u) raw)
    (positive : 0 < total) (divisible : total % 16 = 0) (cap : total/16 ≤ 1024)
    (range : ∀ s t, t < B.length s → ∀ k : Pos, raw s (t*4+k.val) ≠ invalid →
      raw s (t*4+k.val) < total) :
    Generated (assemble u raw total) total := by
  apply from_bytes _ (built u total same).1
  refine ⟨positive,divisible,cap,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro s t live k active
  change (Model.batch u).idx (s,t) k ≠ invalid at active
  change (Model.batch u).idx (s,t) k < total
  rw [← same s t live k] at active ⊢
  exact range s t live k active

/-- Direct premises for a fixed caller. The split is needed only by
the metadata statement. Queue progress and hardware are external. -/
theorem ready (p : Parameters u total) (h : Bound u raw total) (shape : Split B)
    (limit : ∀ d r, reported u raw total d r ≤ 44739242) :
    Generated u total ∧ u.Routed ∧ Routing (Model.batch u) (Model.layout u) ∧
    (∀ d, Q1.Progress.Output.Evening.Fits B d) ∧
    ∀ s c d r, Notify.written (Model.batch u) raw total s c d r = B.words c d r s :=
  ⟨from_bytes p h,routed (from_bytes p h),partition p,(output_iff h).mpr limit,metadata h shape⟩

#assert_proof_axioms from_bytes
#assert_proof_axioms exact_conditions
#assert_proof_axioms reported_eq
#assert_proof_axioms output_iff
#assert_proof_axioms from_world
#assert_proof_axioms metadata
#assert_proof_axioms fields
#assert_proof_axioms unchanged
#assert_proof_axioms built
#assert_proof_axioms assembled
#assert_proof_axioms ready
#print axioms exact_conditions
#print axioms output_iff
#print axioms from_world
#print axioms assembled
#print axioms ready
end Q1.OccurrenceDelivery.LayoutSource.Original
