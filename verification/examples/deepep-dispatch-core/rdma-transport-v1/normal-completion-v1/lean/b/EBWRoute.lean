import O1Streams

/-! Keep the interleaving of decisions, then use the source-local
ordinal in ParamMerge to look up the original packet token. Coverage,
not a guessed execution order, identifies each domain's target list. -/
namespace Q1.Progress.Output.Evening.Walk
open CommVerify.DeepEP.Normal

def route (p : Chain.Streams) (r : R) (bs : Chain.Log) (base : D → Nat) : Route :=
  let z := Chain.hits p r bs
  ⟨z.length,Chain.selected p r,base,fun i => (z[i]?.getD (0,0)).1⟩

variable {p : Chain.Streams} {r : R} {bs : Chain.Log} {chunk : Nat}

def keep (p : Chain.Streams) (r : R) : Merge.Mask :=
  fun s i => Chain.takes p r (s,i)

def tickets (p : Chain.Streams) (r : R) (bs : Chain.Log) (base : D → Nat) : Route :=
  Merge.route (Chain.examined bs) (keep p r) base

theorem targets (h : Chain.spans p r chunk 0 bs = true)
    (k : ∀ s, Chain.track s (p s).length 0 0 bs = true) (base : D → Nat) (s : D) :
    (route p r bs base).targets s =
      ((tickets p r bs base).targets s).map (fun i => (Chain.get p s i).token) := by
  have all : Merge.project s (Chain.examined bs) = List.range (p s).length := by
    simpa [List.range_eq_range'] using (Chain.coverage h s 0 0 (k s)).2
  have image : (List.range (p s).length).map (Chain.get p s) = p s := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [Chain.get,List.getElem?_eq_getElem hi]
  change Chain.selected p r s =
    ((Merge.project s (Chain.examined bs)).filter (keep p r s)).map _
  have lift := congrArg (fun xs : List Chain.Packet =>
    (xs.filter (fun t => t.mask.testBit r.val)).map Chain.Packet.token) image
  rw [all,Chain.selected,← lift,List.filter_map,List.map_map]
  rfl

theorem enough (h : Chain.spans p r chunk 0 bs = true)
    (k : ∀ s, Chain.track s (p s).length 0 0 bs = true) (base : D → Nat) (s : D) :
    let t := route p r bs base
    count t.domain s t.n = (t.targets s).length := by
  dsimp only
  rw [targets h k base s,List.length_map]
  exact Merge.enough (Chain.examined bs) (keep p r) base s

theorem token (h : Chain.spans p r chunk 0 bs = true)
    (k : ∀ s, Chain.track s (p s).length 0 0 bs = true) (base : D → Nat)
    (j : (route p r bs base).T) :
    let t := route p r bs base
    let x := ((Chain.hits p r bs)[j.val]?).getD (0,0)
    x.1 = t.src j ∧ (Chain.get p x.1 x.2).token = t.token j := by
  let z := Chain.hits p r bs
  let x := (z[j.val]?).getD (0,0)
  let m := tickets p r bs base
  have hi : j.val < z.length := j.isLt
  have atJ : x = z[j.val] := by simp [x,List.getElem?_eq_getElem hi]
  have src : (m.src j,m.token j) = x :=
    (Merge.token (Chain.examined bs) (keep p r) base j).trans atJ.symm
  have bound : m.ordinal j < (m.targets (m.src j)).length :=
    Nat.lt_of_lt_of_eq (Route.Valid.later (r := m) j j.isLt)
      (Merge.enough (Chain.examined bs) (keep p r) base (m.src j))
  have pick : (m.targets (m.src j))[m.ordinal j]? = some x.2 := by
    have value : m.token j = x.2 := congrArg Prod.snd src
    rw [← value]
    simp [Route.token,List.getElem?_eq_getElem bound]
  refine ⟨rfl,?_⟩
  change (Chain.get p (m.src j) x.2).token =
    (((route p r bs base).targets (m.src j))[m.ordinal j]?).getD 0
  rw [targets h k base (m.src j),List.getElem?_map,pick]
  rfl

theorem order (B : Launch) (d c : D) (r : R) (s : S) :
    (Chain.selected (Bridge.packets B d c) r s).Pairwise (· < ·) := by
  have ord : (Bridge.packets B d c s).Pairwise
      (fun x y => x.token < y.token) := by
    unfold Bridge.packets
    dsimp only
    rw [List.pairwise_map]
    exact ((B.slice c).ordered d s).imp (fun lt => Nat.add_lt_add_left lt _)
  rw [Chain.selected,List.pairwise_map]
  exact ord.filter _

#assert_proof_axioms enough
#assert_proof_axioms token
#assert_proof_axioms order
#print axioms enough
#print axioms token
#print axioms order
end Q1.Progress.Output.Evening.Walk
