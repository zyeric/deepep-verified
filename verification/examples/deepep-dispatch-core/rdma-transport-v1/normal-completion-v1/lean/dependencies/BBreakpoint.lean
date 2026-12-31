import BFeasible

/-! The first unsupported credit on the two-channel boundary example
is now also the first obstruction for the actual F2 prefix relation.
No claim of global shortest schedule is required. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {c d : D} {s : S} {i n m t : Nat}

theorem missed {v : Pair.Trace B} (bad : Endpoint.Missing v i c d s t m) :
    ¬ Lift.ReadAt (v.channel c) d i := by
  intro read
  have req := (sameRequest (u := v.channel c) (d := d) (s := s) (h := i) (w := Input.warp t)).mpr
    ⟨t,rfl,bad.asked⟩
  obtain ⟨j,le,eq⟩ := read.credit _ _ req
  exact bad.absent j le (eq.trans bad.amount)

theorem freshBefore {v : Pair.Trace B} (cold : v.state 0 = Pair.initial B)
    (clear : ∀ j, j < n → ∀ e l, ((v.offer j).atChannel e).sample l = none) :
    Exact v n ∧ CanFinish B (tape v.offer n) (v.state n) := by
  obtain ⟨already,ready⟩ := freshTape cold clear
  exact ⟨(exactIff cold n).mpr already,
    (atCut cold n (fun c d => .inr (ready c d))).mpr already⟩

theorem earliest {v : Pair.Trace B} (cold : v.state 0 = Pair.initial B)
    (clear : ∀ j, j < i → ∀ e l, ((v.offer j).atChannel e).sample l = none)
    (bad : Endpoint.Missing v i c d s t m) :
    Lift.Breaks (v.channel c) d i ∧
    ∀ k, (Exact v k ↔ k ≤ i) ∧ (CanFinish B (tape v.offer k) (v.state k) ↔ k ≤ i) := by
  have old := (freshTape cold clear).1
  have first := Lift.breaksAt (coldChannel v cold c) (old c d) (missed bad)
  refine ⟨first,?_⟩
  intro k
  have good (le : k ≤ i) := freshBefore (n := k) cold
    (fun j lt => clear j (Nat.lt_of_lt_of_le lt le))
  exact ⟨⟨fun h => (first.sharp c k).mp (h c d),fun le => (good le).1⟩,
    ⟨fun h => ((bad.threshold cold k).2).mp (necessary h).2,fun le => (good le).2⟩⟩

open Trial (launch)
variable {v w u : Pair.Trace launch}

theorem otherBranch (h : Contrast c s v w i) : Admissible w := by
  intro e d j
  apply (freshTape (n := j+1) h.other.safe.cold ?_).1 e d j (Nat.lt_succ_self _)
  intro k _ b l
  by_cases edge : k = i+1
  · rw [edge,h.other.selected]
    unfold Choice.atChannel; split <;> rfl
  · rw [h.other.other k edge,h.bad.ordinary k edge]
    unfold Choice.atChannel; split <;> rfl

theorem cutoff (h : Endpoint.Boundary c s v w i)
    (kept : Realizes u (tape v.offer (i+2))) :
    Lift.Breaks (u.channel c) 0 (i+1) ∧
    ∀ k, (Exact u k ↔ k ≤ i+1) ∧ (CanFinish launch (tape u.offer k) (u.state k) ↔ k ≤ i+1) := by
  have b := h.original.bad
  have real := (atPrefix _ b.cold (i+2)).2
  have wrong : Endpoint.Missing v (i+1) c 0 s 4 1 :=
    ⟨(h.lost v real _).1.mpr (Nat.le_refl _),b.asks,b.sample,fun k _ => (b.noAmount k).1⟩
  have agree (e) : CommonPast (v.channel e) (u.channel e) (i+2) := by
    have same := real.coincide kept e
    rwa [tape_length] at same
  refine earliest kept.init ?_ (wrong.keep agree)
  intro j lt e l
  have same := kept.keeps
  rw [tape_length] at same
  rw [firstPart kept.init b.cold same j (by omega),b.ordinary j (by omega)]
  unfold Choice.atChannel; split <;> rfl

theorem client {out : Locate.Finding} (found : Locate.run c s n = some out) :
    ∃ v w i, Endpoint.Boundary c s v w i ∧ out.afterCut = i+2 ∧
      (∃ l : Lines w, Eventually (Completed w l)) ∧
      (∀ y : Pair.Trace launch, Realizes y (tape v.offer out.afterCut) →
        Lift.Breaks (y.channel c) 0 (i+1) ∧
        ∀ k, (Exact y k ↔ k < out.afterCut) ∧
          (CanFinish launch (tape y.offer k) (y.state k) ↔ k < out.afterCut)) := by
  obtain ⟨v,w,i,h,_,_,whenAt,_⟩ := Endpoint.locate found
  have a := h.original.other
  let l := paths a.safe.cold (otherBranch h.original)
  refine ⟨v,w,i,h,whenAt,⟨l,(l.witness a.safe.cold a.fair).2.1⟩,?_⟩
  rw [whenAt]
  intro y real
  obtain ⟨edge,each⟩ := cutoff h real
  refine ⟨edge,fun k => ?_⟩
  have time : k ≤ i+1 ↔ k < i+2 := by omega
  exact ⟨(each k).1.trans time,(each k).2.trans time⟩

#assert_proof_axioms missed
#assert_proof_axioms freshBefore
#assert_proof_axioms earliest
#assert_proof_axioms otherBranch
#assert_proof_axioms cutoff
#assert_proof_axioms client
end Q1.Progress.Native.Joint.Mapping
