import NTMinimal
import NWReceiptSeries

/-! One release/acquire pair per nonempty destination fan-in.
    The requested relation is chosen before any comparison. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
open _root_.W2.Mask
set_option maxRecDepth 8192
set_option maxHeartbeats 240000
variable {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {quiet : E → Prop} {N : E → Nat} {s : Nat → E → Prop} {R : E → E → Prop}
    {k : Nat}

def requests (Q : Program E A Nat) (q : E → Prop) (serial : E → Nat)
    (cal : Nat → E → Prop) := Next (Timely Q q serial cal)

local notation "req0" => requests P quiet N s
local notation "clip0" => clipped (extend P X quiet N) s

/-- Even with only one cut of the synchronized program, each projected
    compatible link follows from consistency. No reference input. -/
theorem receiptAt {T : Execution (Receipt.Event req0) Nat}
    (ok : Consistent (program (Receipt.code P req0) (Receipt.cut s req0 k)) T) :
    Consistent (program P (s k)) (Fuse.dataPart T) ∧
      Links (program P (s k)) quiet N s (Fuse.dataPart T) := by
  refine ⟨Receipt.project ok,?_⟩
  intro i j pair
  obtain ⟨live,edge⟩ := (nextAtCut k).mp pair
  exact Receipt.forces ok (edge.1.2 k live) live edge

theorem receiptCovers (Z : Execution E Nat) :
    (∃ T, Receipt.Series (Receipt.code P req0) T (Receipt.cut s req0) ∧ Fuse.dataPart T=Z) ↔
      Receipt.Series P Z s ∧ (∀ i j, Timely P quiet N s i j → Z.cause i j) := by
  rw [Receipt.series_iff]
  exact ⟨fun h => ⟨h.1,(linksIff h.1.valid).mp h.2⟩,
    fun h => ⟨h.1,(linksIff h.1.valid).mpr h.2⟩⟩

theorem receiptFeasible (d : Data P X quiet N) (series : Receipt.Series P X s)
    (within : ∀ i j, R i j → (clip0).cause i j) :
    ∃ T, Receipt.Series (Receipt.code P R) T (Receipt.cut s R) ∧ Fuse.dataPart T=clip0 := by
  have w := clipValid d series.past series.cuts
  exact (Receipt.series_iff _ _ _ _).mpr ⟨⟨w.ok,w.past,w.cuts⟩,within⟩

/-- For any relation implementable on the fixed clipped projection,
    the compatible covers are exactly the requests that cannot be
    omitted if *all compatible causal comparisons* must be forced.
    This says nothing about necessity for RF recovery alone. -/
theorem receiptMinimal (d : Data P X quiet N) (series : Receipt.Series P X s)
    (within : ∀ i j, R i j → (clip0).cause i j) :
    (∀ T, Receipt.Series (Receipt.code P R) T (Receipt.cut s R) →
      ∀ i j, Timely P quiet N s i j → (Fuse.dataPart T).cause i j) ↔
    ∀ i j, req0 i j → R i j := by
  constructor
  · intro force a b edge
    refine Classical.byContradiction ?_
    intro absent
    obtain ⟨U,ok,_,_,_,_,cuts,rule,iff0⟩ :=
      unlink d series.past series.cuts (fun i j => i=a ∧ j=b)
    have bound : Receipt.Bound R U := by
      intro i j r
      refine (rule i j).mpr ⟨within i j r,?_⟩
      rintro ⟨_,rfl,rfl⟩
      exact absent r
    obtain ⟨T,ss,eq⟩ := (Receipt.series_iff P U s R).mpr
      ⟨⟨ok,fun k => (cuts k).1,fun k => (cuts k).2⟩,bound⟩
    have keep := force T ss a b edge.1
    rw [eq] at keep
    exact (iff0 a b edge).mp keep ⟨rfl,rfl⟩
  intro covers T ss
  obtain ⟨ok,binds⟩ := Receipt.forget ss
  exact (linksIff ok.valid).mp (fun i j need => binds i j (covers i j need))

#assert_proof_axioms receiptAt
#assert_proof_axioms receiptCovers
#assert_proof_axioms receiptFeasible
#assert_proof_axioms receiptMinimal
#print axioms receiptMinimal
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
