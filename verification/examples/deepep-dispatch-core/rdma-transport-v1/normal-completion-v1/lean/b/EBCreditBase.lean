import ParamAdmission

/-! Convert one report per scan, including scans with no selected
records, to the existing parametric queue's credit observations. -/
namespace Q1.Progress.Output.Evening.Reserve
open CommVerify.DeepEP.Normal

structure Snapshot where
  lo : Nat
  hi : Nat
  head : Nat

def Snapshot.code (x : Snapshot) := if x.lo=x.hi then 0 else x.head+1

def before (xs : List Snapshot) (get : Snapshot → Nat) (k : Nat) :=
  Q.prev (xs.map get) k

def recent (xs : List Snapshot) (get : Snapshot → Nat) := before xs get xs.length

def Allowed (a g : Nat) (x : Snapshot) :=
  x.lo = a ∧ g ≤ x.head ∧ x.head ≤ a ∧ a ≤ x.hi ∧ x.hi ≤ a+2 ∧
    a+2 ≤ x.head+4 ∧ (a+2 ≤ g+4 → x.head = g)

def Legal (xs : List Snapshot) :=
  ∀ i (h : i < xs.length), Allowed (before xs Snapshot.hi i) (before xs Snapshot.head i) xs[i]

def credit (xs : List Snapshot) : Q.Credit :=
  ⟨2,xs.map Snapshot.head,xs.map Snapshot.code⟩

variable {xs : List Snapshot} {x : Snapshot} {q : Q}

@[simp] theorem recent_last (xs : List Snapshot) (x : Snapshot) (f : Snapshot → Nat) :
    recent (xs ++ [x]) f = f x := by
  simp only [recent,before,Q.prev,List.map_append,List.map_singleton,List.length_append,
    List.length_singleton,Nat.add_one_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem before_old (f : Snapshot → Nat) {k : Nat} (le : k ≤ xs.length) :
    before (xs ++ [x]) f k = before xs f k := by
  unfold before Q.prev
  rw [List.map_append]
  by_cases z : k = 0
  · simp [z]
  · rw [List.getElem?_append_left (by rw [List.length_map]; omega)]

theorem snoc (h : Legal xs)
    (last : Allowed (recent xs Snapshot.hi) (recent xs Snapshot.head) x) :
    Legal (xs ++ [x]) := by
  intro i hi
  have le : i ≤ xs.length := by simp at hi; omega
  rw [before_old _ le,before_old _ le]
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · rw [List.getElem_append_left lt]
    exact h i lt
  · rw [List.getElem_append_right (Nat.le_refl _)]
    simpa [recent] using last

theorem fits (h : Legal xs) (capacity : q.capacity = 4) (tails : q.tails = xs.map Snapshot.hi)
    (funded : ∀ x ∈ xs, x.head = 0 ∨ q.paid x.head) : (credit xs).fits q := by
  refine ⟨by change 0 < 2; decide,by simp [credit,tails],by simp [credit,tails],?_⟩
  intro k
  have lt : k.val < xs.length := by simpa [tails] using k.isLt
  have old : q.beginAt k = before xs Snapshot.hi k.val :=
    congrArg (fun ys => Q.prev ys k.val) tails
  have top : q.top k = xs[k.val].hi := by
    have eq : q.tails[k.val]? = some xs[k.val].hi := by
      refine (congrArg (fun ys : List Nat => ys[k.val]?) tails).trans ?_
      rw [List.getElem?_map,List.getElem?_eq_getElem lt]; rfl
    rw [List.getElem?_eq_getElem k.isLt] at eq
    exact Option.some.inj eq
  have used : (credit xs).used k.val = xs[k.val].head := by
    simp [Q.Credit.used,credit,List.getElem?_eq_getElem lt]
  have obs : (credit xs).observed[k.val]? = some xs[k.val].code := by
    simp [credit,List.getElem?_eq_getElem lt]
  obtain ⟨init,good⟩ := h k.val lt
  unfold Q.Credit.permit
  dsimp only
  rw [old,top,used,capacity,obs]
  exact ⟨good.1,good.2.1,good.2.2.1,good.2.2.2.1,good.2.2.2.2.1,good.2.2.2.2.2,
    funded _ (List.getElem_mem lt),by rw [Snapshot.code,init]⟩

#assert_proof_axioms snoc
#assert_proof_axioms fits
#print axioms fits
end Q1.Progress.Output.Evening.Reserve
