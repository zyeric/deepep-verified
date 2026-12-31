import BMissing

namespace Q1.Progress.Native.Joint.Endpoint
open Extra.Fifo (applied)
variable {B : Launch} {p : List Choice} {z : Pair.State} {v w : Pair.Trace B}
variable {c d e f : D} {s u : S} {t m n i j a b : Nat}

theorem Missing.identify (x : Missing v i c d s t m) (y : Missing v j e f u a b)
    (cold : v.state 0 = Pair.initial B) : i = j ∧ c = e ∧ s = u ∧ t = a := by
  have ij := (y.threshold cold i).1.mp x.first
  have ji := (x.threshold cold j).1.mp y.first
  have equal := Nat.le_antisymm ij ji
  subst j
  have side := x.position.1.symm.trans y.position.1
  subst e
  exact ⟨rfl,rfl,Site.start.inj (x.asked.site.symm.trans y.asked.site)⟩

theorem missingReplay (ran : Global B p z) (lost : ¬ Extendible B p z) :
    PrefixResult B p z ∧ ∃ i c d s t m, i < p.length ∧
      ∀ v : Pair.Trace B, Realizes v p →
        Missing v i c d s t m ∧ (∀ j, applied (v.channel c) d s j ≠ m) ∧
        (∀ k, Extendible B (tape v.offer k) (v.state k) ↔ k ≤ i) ∧
        AtTime v i ∧ AtTime v (i+1) := by
  have ext := continuation ran
  have base : Realizes (extend B p) p := ⟨ext.properties.cold,ext.same⟩
  have no : ¬ Accepts (extend B p) p.length := fun yes =>
    lost ((replay ran).mpr (fun _ real => (invariant base real).mp yes))
  obtain ⟨k,c,d,s,t,m,lt,first⟩ := firstMissing no
  refine ⟨compose ran,k,c,d,s,t,m,lt,?_⟩
  intro y real
  have continued : Missing y k c d s t m :=
    first.keep (fun e => (base.coincide real e).earlier lt)
  exact ⟨continued,(continued.gap real.init).2.2,fun i => (continued.threshold real.init i).2,
    safeAt y real.init _,safeAt y real.init _⟩

theorem Missing.blocksOne (x : Missing v i c d s t 1)
    {y fs} (run : ForwardCredit.Pipeline.Prefix (CreditBridge.link (B.slice c) c d)
      ((B.slice c).policy d) y fs) :
    (y.input s).observed (Input.warp t) ≠ ((v.state (i+1) c).tx s).cache d (Input.warp t) := by
  rw [x.position.2.2.2.2]
  exact noIntermediate (CreditBridge.layout (B.slice c) c d).1 (Nat.le_refl 2)
    (ForwardCredit.Pipeline.project run).1 s _

open Trial (launch)

theorem locate {out : Locate.Finding} (found : Locate.run c s n = some out) :
    ∃ v w i, Boundary c s v w i ∧ out.applyStep = i ∧ out.packStep = i+1 ∧ out.afterCut = i+2 ∧
      ∀ y : Pair.Trace launch, Realizes y (tape v.offer out.afterCut) →
        Missing y out.packStep c 0 s 4 1 ∧
        ∀ k, (PipelineExact c s (y.state k c) ↔ k < out.afterCut) ∧
          (Extendible launch (tape y.offer k) (y.state k) ↔ k < out.afterCut) := by
  obtain ⟨v,w,i,j,m,h,_,_,rfl⟩ := Locate.certifies found
  have x := boundary h
  refine ⟨v,w,i,x,rfl,rfl,rfl,?_⟩
  intro y real
  have full := (atPrefix v h.bad.cold (i+2)).2
  have before := (x.lost v full (i+1)).1.mpr (Nat.le_refl _)
  have original : Missing v (i+1) c 0 s 4 1 :=
    ⟨before,h.bad.asks,h.bad.sample,fun k _ => (h.bad.noAmount k).1⟩
  have common (e) : CommonPast (v.channel e) (y.channel e) (i+2) := by
    have same := full.coincide real e
    rwa [tape_length] at same
  refine ⟨original.keep common,fun k => ?_⟩
  have time : k ≤ i+1 ↔ k < i+2 := by omega
  exact ⟨(x.lost y real k).2.2.trans time,(x.lost y real k).2.1.trans time⟩

#assert_proof_axioms Missing.identify
#assert_proof_axioms missingReplay
#assert_proof_axioms Missing.blocksOne
#assert_proof_axioms locate
end Q1.Progress.Native.Joint.Endpoint
