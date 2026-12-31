import BContract
import BObstruction
import BSibling

/-! Keep the exact issue fixed in the two histories, not just the bound.
The last named read is at the packing site in both histories. -/
namespace Q1.Progress.Native.Joint
open Trial (launch Defect Alternative)
open Extra.Fifo (issued applied)
variable {v w : Pair.Trace launch} {c : D} {s : S} {i j : Nat}

def PipelineExact (c : D) (s : S) (x : World) : Prop :=
  ∃ y fs, ForwardCredit.Pipeline.Prefix (CreditBridge.link (launch.slice c) c 0)
    ((launch.slice c).policy 0) y fs ∧
    (y.input s).observed (Input.warp 4) = (x.tx s).cache 0 (Input.warp 4)

theorem failsAt (bad : Defect c s v i) (k : Nat) :
    PipelineExact c s (v.state k c) ↔ k ≤ i+1 := by
  constructor
  · rintro ⟨y,fs,model,eq⟩
    apply Nat.le_of_not_gt
    intro later
    exact bad.blocks k (by omega) (CreditBridge.layout (launch.slice c) c 0).1 (Nat.le_refl 2)
      (ForwardCredit.Pipeline.project model).1 eq
  · intro early
    refine ⟨_,[],.initial,?_⟩
    by_cases lt : k ≤ i
    · exact ((bad.firstPayment.small k lt).cache _).symm
    have same : k = i+1 := by omega
    subst k
    change _ = (((v.channel c).state (i+1)).tx s).cache 0 (Input.warp 4)
    rw [bad.firstPayment.unchanged]
    exact ((bad.firstPayment.small i (Nat.le_refl _)).cache _).symm

theorem paidNow (cold : v.state 0 = Pair.initial launch)
    (early : ∀ h, h ≤ i → (v.state h c).heads s 0 = 0)
    (site : (v.channel c).site (i+1) = .start s 4)
    (pack : CreditBridge.Pack (v.channel c) s 4 (i+1)) :
    ∃ j, Permitted launch c (v.channel c) 0 s 4 (i+1) j i (i+1) 4 ((v.state (i+1) c).heads s 0) := by
  obtain ⟨hit,eq,_⟩ := Trial.hits c s
  obtain ⟨j,g,h,t,m,permit⟩ := ((safeAt v cold (i+2)).channels c).pack (i+1) (by omega)
    0 s 4 pack hit (by rw [eq]; decide)
  have clocks := permit.bill.actual.clocks
  have value := permit.bill.actual.cover.amount.2
  have rise := permit.bill.actual.cover.amount.1
  have gi : g = i := by
    by_cases old : g < i
    · have empty : applied (v.channel c) 0 s (g+1) = 0 := early _ old
      omega
    · omega
  have read : h = i+1 := by omega
  subst g h m
  have same := (Site.start.inj (site.symm.trans permit.bill.actual.asked.site)).2
  subst t
  exact ⟨j,permit⟩

structure Contrast (c : D) (s : S) (v w : Pair.Trace launch) (i : Nat) : Prop where
  bad : Defect c s v i
  other : Alternative c s v w i
  both : Contract v ∧ Contract w
  last : ∀ n, PipelineExact c s (v.state n c) ↔ n ≤ i+1
  same : ∃ j m, 1 < m ∧
    Permitted launch c (v.channel c) 0 s 4 (i+1) j i (i+1) 4 m ∧
    Permitted launch c (w.channel c) 0 s 4 (i+1) j i (i+1) 4 m ∧
    cache (v.channel c) 0 s 4 (i+2) = 1 ∧ cache (w.channel c) 0 s 4 (i+2) = m
  persist : Eventually (fun n => End v n ∧ End w n ∧ ¬ PipelineExact c s (v.state n c))

theorem contrast (c : D) (s : S) : ∃ v w i, Contrast c s v w i := by
  obtain ⟨v,i,bad⟩ := Trial.refute c s
  obtain ⟨w,alt⟩ := bad.alternative
  have a := contract v bad.cold bad.fair
  have b := contract w alt.safe.cold alt.fair
  refine ⟨v,w,i,bad,alt,⟨a,b⟩,failsAt bad,?_,?_⟩
  · have site : (w.channel c).site (i+1) = .start s 4 := by
      change ((w.offer (i+1)).atChannel c).site = _
      rw [alt.selected]
      simp [Trial.chooseFresh,Choice.atChannel,fresh]
    obtain ⟨j,left⟩ := paidNow bad.cold (fun _ h => (bad.firstPayment.small _ h).unpaid)
      bad.asks.site bad.reuse
    obtain ⟨k,right⟩ := paidNow alt.safe.cold (fun n h => by
      rw [alt.sameWorld n (by omega)]; exact (bad.firstPayment.small _ h).unpaid) site alt.alternate
    rw [alt.sameWorld (i+1) (Nat.le_refl _)] at right
    have kj : k = j := by
      have before := right.bill.actual.cover.before
      apply left.bill.actual.cover.unique
      have step := right.bill.actual.cover.issue
      change ((w.state k c).scan 0).issued s < ((w.state (k+1) c).scan 0).issued s ∧
        ((w.state (k+1) c).scan 0).issued s = _ at step
      rw [alt.sameWorld k (by omega),alt.sameWorld (k+1) (by omega)] at step
      exact step
    subst k
    exact ⟨_,_,bad.firstPayment.threshold,left,right,(bad.persistent _ (Nat.le_refl _)).1,alt.reads⟩
  · obtain ⟨l,f⟩ := a.finish
    obtain ⟨r,g⟩ := b.finish
    exact ⟨max (max l r) (i+2),fun n ge => ⟨f _ (by omega),g _ (by omega),
      fun ok => by have := (failsAt bad n).mp ok; omega⟩⟩

#assert_proof_axioms failsAt
#assert_proof_axioms paidNow
#assert_proof_axioms contrast
end Q1.Progress.Native.Joint
