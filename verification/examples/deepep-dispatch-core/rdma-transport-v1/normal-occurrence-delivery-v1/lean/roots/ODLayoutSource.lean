import ODInput
import ODLayoutMask

/-!
Bind one existing launch to the layout computed from its own four ID words.
Only the layout call, its consumption, and the rank geometry are modeled
here. Coherent application wiring and the CUDA execution remain external.
-/
namespace Q1.OccurrenceDelivery.LayoutSource
open Q1.Progress (Launch)
open RankBlocks

variable {B : Launch} {u : Q1.Progress.Output.DLayout.SharedInput B} {total : Nat}

/-- The uncached host size guards, correspondence of the receiver's
intervals to the same total, and the separate expert value precondition. -/
structure Parameters {B : Launch} (u : Q1.Progress.Output.DLayout.SharedInput B) (total : Nat) : Prop where
  positive : 0 < total
  divisible : total % 16 = 0
  cap : total / 16 ≤ 1024
  lower : ∀ d r, u.lo d r = (8*d.val+r.val)*(total / 16)
  width : ∀ d r, u.experts d r = total / 16
  range : ∀ s t, t < B.length s → ∀ k : Pos, u.data s t (1544+k.val) ≠ invalid →
    u.data s t (1544+k.val) < total

/-- The consumer uses the producer's whole metadata word, in the
same token row and destination domain. No membership test is assumed. -/
structure Generated {B : Launch} (u : Q1.Progress.Output.DLayout.SharedInput B) (total : Nat) : Prop
    extends Parameters u total where
  used : ∀ s t, t < B.length s → ∀ d,
    B.mask s d t = mask d (total / 16) ((Model.batch u).idx (s,t))

theorem geometry (h : Parameters u total) :
    Model.layout u = uniformLayout (total / 16) := by
  have main : (Model.layout u).lo = (uniformLayout (total / 16)).lo :=
    funext fun z => h.lower z.1 z.2
  have widths : (Model.layout u).width = (uniformLayout (total / 16)).width :=
    funext fun z => h.width z.1 z.2
  change Layout.mk (Model.layout u).lo (Model.layout u).width = _
  rw [main,widths]

theorem partition (h : Parameters u total) :
    Routing (Model.batch u) (Model.layout u) := by
  rw [geometry h]
  exact host_routing (Model.legal u) h.positive h.divisible h.cap
    (fun p hp k => h.range p.1 p.2 hp k)

theorem routed (h : Generated u total) : u.Routed := by
  obtain ⟨pos,_,_,small⟩ := host_bounds h.positive h.divisible h.cap
  intro s t ht d r
  rw [h.used s t ht d]
  have hit := mask_chosen (b := Model.batch u) (p := (s,t)) (Model.legal u) ht pos small (d,r)
  rw [← geometry h.toParameters] at hit
  exact hit.trans ⟨And.right,fun own => ⟨ht,own⟩⟩

/-- The final conjunct is the body of Model.UniqueOwners. Keeping it
unfolded avoids importing the completed execution and its receiver. -/
theorem route (h : Generated u total) :
    u.Routed ∧ Fits (Model.layout u) ∧
    ∀ p, InBatch (Model.batch u) p → ∀ k, (Model.batch u).idx p k ≠ invalid →
      ∃ z, Owns (Model.layout u) z ((Model.batch u).idx p k) ∧
        ∀ y, Owns (Model.layout u) y ((Model.batch u).idx p k) → y = z := by
  have good := partition h.toParameters
  refine ⟨routed h,good.fits,?_⟩
  intro p hp k hk
  exact ⟨_,(good.exactOwner p hp k hk _).mpr rfl,
    fun y owns => (good.exactOwner p hp k hk y).mp owns⟩

/-- Construct the launch mask upstream of any trace or observation.
The original length, cut, lag, hidden and top-k values remain unchanged. -/
def launch (u : Q1.Progress.Output.DLayout.SharedInput B) (total : Nat) : Launch :=
  { B with mask := fun s d t => mask d (total / 16) ((Model.batch u).idx (s,t)) }

def supplied (u : Q1.Progress.Output.DLayout.SharedInput B) (total : Nat) :
    Q1.Progress.Output.DLayout.SharedInput (launch u total) where
  data := u.data
  hidden := u.hidden
  top := u.top
  lo d r := (8*d.val+r.val)*(total / 16)
  experts _ _ := total / 16
  pad := u.pad

theorem same_batch (u : Q1.Progress.Output.DLayout.SharedInput B) (total : Nat) :
    Model.batch (supplied u total) = Model.batch u := rfl

theorem generated (u : Q1.Progress.Output.DLayout.SharedInput B) (positive : 0 < total)
    (divisible : total % 16 = 0) (cap : total / 16 ≤ 1024)
    (range : ∀ s t, t < B.length s → ∀ k : Pos, u.data s t (1544+k.val) ≠ invalid →
      u.data s t (1544+k.val) < total) :
    Generated (supplied u total) total :=
  ⟨⟨positive,divisible,cap,fun _ _ => rfl,fun _ _ => rfl,range⟩,fun _ _ _ _ => rfl⟩

#assert_proof_axioms geometry
#assert_proof_axioms partition
#assert_proof_axioms routed
#assert_proof_axioms route
#assert_proof_axioms same_batch
#assert_proof_axioms generated
#print axioms route
#print axioms generated
end Q1.OccurrenceDelivery.LayoutSource
