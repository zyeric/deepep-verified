import ParamQueue

namespace CommVerify.DeepEP.Normal.Merge

abbrev Tickets := List (D × Nat)
abbrev Mask := D → Nat → Bool

-- Scan order is the interleaving. Each domain keeps its own input offsets.
def project (s : D) (xs : Tickets) :=
  (xs.filter (fun x => decide (x.1 = s))).map Prod.snd

def hits (xs : Tickets) (keep : Mask) :=
  xs.filter (fun x => keep x.1 x.2)

def route (xs : Tickets) (keep : Mask) (base : D → Nat) : Route where
  n := (hits xs keep).length
  targets s := (project s xs).filter (keep s)
  base := base
  src i := (((hits xs keep)[i]?).getD (0,0)).1

variable (xs : Tickets) (keep : Mask) (base : D → Nat)

theorem projected (s : D) :
    project s (hits xs keep) = (route xs keep base).targets s := by
  change project s (hits xs keep) = (project s xs).filter (keep s)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,a⟩ := x
    unfold project hits at *
    rw [List.filter_filter] at ih
    by_cases h : t = s
    · subst t
      cases b : keep s a <;> simp [b, ih]
    · cases b : keep t a <;> simp [b,h,ih]

private theorem append (s : D) (ys : Tickets) :
    project s (xs ++ ys) = project s xs ++ project s ys := by
  simp [project]

theorem source {i : Nat} (h : i < (hits xs keep).length) :
    (route xs keep base).src i = (hits xs keep)[i].1 := by
  simp [route,List.getElem?_eq_getElem h]

-- The receiver cursor before a ticket counts precisely earlier hits in its domain.
theorem prefixCount (s : D) (i : Nat) (h : i ≤ (hits xs keep).length) :
    count (route xs keep base).domain s i =
      (project s ((hits xs keep).take i)).length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count,ih (by omega),List.take_succ_eq_append_getElem h,append,List.length_append]
    unfold Route.domain
    rw [source xs keep base h]
    by_cases e : (hits xs keep)[i].1 = s
    · simp [project,e]
    · have ne : (hits xs keep)[i].1.val ≠ s.val := fun u => e (Fin.ext u)
      simp [project,e,ne]

theorem enough (s : D) :
    count (route xs keep base).domain s (route xs keep base).n =
      ((route xs keep base).targets s).length := by
  change count _ _ (hits xs keep).length = _
  rw [prefixCount xs keep base s _ (Nat.le_refl _),List.take_length,projected xs keep base]

theorem valid (order : ∀ s, (project s xs).Pairwise (· < ·))
    (space : base 0 + ((project 0 xs).filter (keep 0)).length ≤ base 1) :
    (route xs keep base).Valid :=
  ⟨enough xs keep base,fun s => (order s).filter _,space⟩

-- The exact source and token are independent of any ordering premise.
theorem token (j : (route xs keep base).T) :
    ((route xs keep base).src j, (route xs keep base).token j) =
      (hits xs keep)[j.val]'j.isLt := by
  have hj : j.val < (hits xs keep).length := j.isLt
  have hs := source xs keep base hj
  apply Prod.ext
  · exact hs
  change (route xs keep base).token j = (hits xs keep)[j.val].2
  unfold Route.token Route.ordinal
  rw [show (route xs keep base).domain j = ((route xs keep base).src j).val from rfl,
    prefixCount xs keep base _ _ (Nat.le_of_lt hj),hs,← projected xs keep base]
  let ys := hits xs keep
  let s := ys[j.val].1
  let p := project s (ys.take j.val)
  have decomp : project s ys = (p ++ [ys[j.val].2]) ++ project s (ys.drop (j.val+1)) := by
    have eq := congrArg (project s) (List.take_append_drop (j.val+1) ys)
    rw [append,List.take_succ_eq_append_getElem hj,append] at eq
    simpa [project,s,p,ys] using eq.symm
  change ((project s ys)[p.length]?).getD 0 = ys[j.val].2
  rw [decomp,List.getElem?_append_left (by simp),List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem uniqueHit (v : (route xs keep base).Valid) (s : D) (a : Nat) :
    (s,a) ∈ hits xs keep ↔
      ∃ j : (route xs keep base).T, (route xs keep base).src j = s ∧
        (route xs keep base).token j = a ∧ ∀ i : (route xs keep base).T,
          (route xs keep base).src i = s → (route xs keep base).token i = a → i = j := by
  constructor
  · intro mem
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
    let j : (route xs keep base).T := ⟨i,hi⟩
    have pair := (token xs keep base j).trans eq
    have hs : (route xs keep base).src j = s := congrArg Prod.fst pair
    have ha : (route xs keep base).token j = a := congrArg Prod.snd pair
    exact ⟨j,hs,ha,fun k h t => v.unique k j (h.trans hs.symm) (.inl (t.trans ha.symm))⟩
  · rintro ⟨j,rfl,rfl,_⟩
    rw [token xs keep base j]
    exact List.getElem_mem _

theorem selected (v : (route xs keep base).Valid) (s : D) (a m : Nat)
    (range : project s xs = List.range m) :
    (∃ j : (route xs keep base).T,
      (route xs keep base).src j = s ∧ (route xs keep base).token j = a) ↔
      a < m ∧ keep s a = true := by
  apply Route.selected _ _ v
  exact congrArg (List.filter (keep s)) range

-- Any list of domain visits, including runs of misses and a missing domain.
-- An input ticket advances its source cursor even when it does not match.
def emit (acc : Tickets) (s : D) := acc ++ [(s,(project s acc).length)]
def scan (ds : List D) : Tickets := ds.foldl emit []

private theorem projectionFold (s : D) (ds : List D) (acc : Tickets) (m : Nat)
    (h : project s acc = List.range m) :
    project s (ds.foldl emit acc) = List.range (m + ds.count s) := by
  induction ds generalizing acc m with
  | nil => simpa using h
  | cons t ds ih =>
    rw [List.foldl_cons,List.count_cons]
    by_cases e : t = s
    · subst t
      have step : project s (emit acc s) = List.range (m+1) := by
        rw [emit,append,h,List.range_succ]
        simp [project]
      rw [ih _ _ step]
      simp [Nat.add_assoc,Nat.add_comm 1]
    · have step : project s (emit acc t) = List.range m := by
        rw [emit,append,h]
        simp [project,e]
      rw [ih _ _ step]
      simp [e]

theorem projection (ds : List D) (s : D) :
    project s (scan ds) = List.range (ds.count s) := by
  simpa [scan] using projectionFold s ds [] 0 rfl

private theorem mapFold (ds : List D) (acc : Tickets) :
    (ds.foldl emit acc).map Prod.fst = acc.map Prod.fst ++ ds := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih => simp [ih,emit]

theorem schedule (ds : List D) : (scan ds).map Prod.fst = ds := by
  simpa [scan] using mapFold ds []

def packed (ds : List D) (keep : Mask) (start : Nat) (s : D) :=
  if s = 0 then start else start + (Route.filter (ds.count 0) (keep 0)).length

def generated (ds : List D) (keep : Mask) (start : Nat) :=
  route (scan ds) keep (packed ds keep start)

theorem generatedValid (ds : List D) (start : Nat) :
    (generated ds keep start).Valid := by
  apply valid
  · intro s
    rw [projection]
    exact List.pairwise_lt_range
  · simp [packed,projection,Route.filter]

theorem generatedSelected (ds : List D) (start : Nat) (s : D) (a : Nat) :
    (∃ j : (generated ds keep start).T,
      (generated ds keep start).src j = s ∧ (generated ds keep start).token j = a) ↔
      a < ds.count s ∧ keep s a = true :=
  selected _ _ _ (generatedValid keep ds start) s a _ (projection ds s)

-- Cuts are counts of examined candidates. Misses can publish repeated values.
def posted (k : Nat) := (hits (xs.take k) keep).length

theorem postedMono {i j : Nat} (le : i ≤ j) : posted xs keep i ≤ posted xs keep j := by
  have hp := List.take_prefix i (xs.take j)
  rw [List.take_take, Nat.min_eq_left le] at hp
  exact (hp.filter (fun x : D × Nat => keep x.1 x.2)).length_le

theorem postedBound (i : Nat) : posted xs keep i ≤ (hits xs keep).length :=
  ((List.take_prefix i xs).filter (fun x : D × Nat => keep x.1 x.2)).length_le

theorem step {i : Nat} (h : i < xs.length) :
    posted xs keep (i+1) = posted xs keep i + if keep xs[i].1 xs[i].2 then 1 else 0 := by
  unfold posted hits
  rw [List.take_succ_eq_append_getElem h,List.filter_append,List.length_append]
  cases b : keep xs[i].1 xs[i].2 <;> simp [b]

theorem hitAt {i : Nat} (h : i < xs.length) (yes : keep xs[i].1 xs[i].2 = true) :
    (hits xs keep)[posted xs keep i]? = some xs[i] := by
  have eq := congrArg (fun ys => hits ys keep) (List.take_append_drop (i+1) xs)
  have decomp : hits xs keep = (hits (xs.take i) keep ++ [xs[i]]) ++ hits (xs.drop (i+1)) keep := by
    simp only [List.take_succ_eq_append_getElem h,hits,List.filter_append] at eq
    have one : hits [xs[i]] keep = [xs[i]] := by simp [hits,yes]
    unfold hits at one
    rw [one] at eq
    exact eq.symm
  unfold posted
  rw [decomp,List.getElem?_append_left (by simp),List.getElem?_append_right (Nat.le_refl _)]
  simp

variable (ds : List D) (start cap : Nat) (stop : Nat → Nat) (cuts : List Nat)

def queue : Q :=
  ⟨generated ds keep start,cap,stop,cuts.map (posted (scan ds) keep)⟩

theorem queueValid (positive : 0 < cap) (ord : cuts.Pairwise (· ≤ ·))
    (batches : ∀ j, (queue keep ds start cap stop cuts).bounds j) :
    (queue keep ds start cap stop cuts).Valid := by
  refine ⟨generatedValid keep ds start,positive,batches,?_,?_⟩
  · exact List.pairwise_map.mpr (ord.imp (fun hij => postedMono _ _ hij))
  · intro k
    have mem : (queue keep ds start cap stop cuts).top k ∈ cuts.map (posted (scan ds) keep) :=
      List.getElem_mem k.isLt
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact postedBound _ _ _

theorem queueTicket (j : (queue keep ds start cap stop cuts).I) :
    let q := queue keep ds start cap stop cuts
    (q.src j,q.token j) = (hits (scan ds) keep)[j.val]'j.isLt :=
  token _ _ _ j

-- One post after every candidate and one consumed ticket per batch give
-- an admissible partition for any schedule, mask, and positive capacity.
private theorem covers (k : Nat) (le : k ≤ xs.length) (j : Nat) (lt : j < posted xs keep k) :
    ∃ i, i < k ∧ posted xs keep (i+1) = j+1 := by
  induction k with
  | zero => simp [posted,hits] at lt
  | succ k ih =>
    by_cases e : j < posted xs keep k
    · obtain ⟨i,hi,f⟩ := ih (by omega) e
      exact ⟨i,by omega,f⟩
    · have := step xs keep (i:=k) le
      exact ⟨k,by omega,by split at this <;> omega⟩

def singleCuts (ds : List D) := (List.range (scan ds).length).map Nat.succ

theorem singleValid (positive : 0 < cap) :
    (queue keep ds start cap Nat.succ (singleCuts ds)).Valid := by
  apply queueValid keep ds start cap Nat.succ (singleCuts ds) positive
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => by omega))
  · intro j
    have hj : j.val < (hits (scan ds) keep).length := j.isLt
    have before : j.val < posted (scan ds) keep (scan ds).length := by
      simpa [posted] using hj
    obtain ⟨i,hi,eq⟩ := covers _ _ _ (Nat.le_refl _) _ before
    refine ⟨Nat.lt_succ_self _,j.isLt,Nat.add_le_add_left positive _,?_,?_⟩
    · exact fun h => False.elim ((Nat.lt_irrefl _) h)
    · exact List.mem_map.mpr ⟨i+1,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,eq⟩

theorem queueUnique (s : D) (a : Nat) :
    let q := queue keep ds start cap stop cuts
    (a < ds.count s ∧ keep s a = true) ↔
      ∃ j : q.I, q.src j = s ∧ q.token j = a ∧
        ∀ i : q.I, q.src i = s → q.token i = a → i = j := by
  have sel := generatedSelected keep ds start s a
  have v := generatedValid keep ds start
  constructor
  · intro h
    obtain ⟨j,f,t⟩ := sel.mpr h
    exact ⟨j,f,t,fun i fi ti => v.unique i j (fi.trans f.symm) (.inl (ti.trans t.symm))⟩
  · rintro ⟨j,f,t,_⟩
    exact sel.mp ⟨j,f,t⟩

#assert_proof_axioms queueUnique
#assert_proof_axioms schedule
#assert_proof_axioms token
#assert_proof_axioms valid
#assert_proof_axioms uniqueHit
#assert_proof_axioms generatedSelected
#assert_proof_axioms hitAt
#assert_proof_axioms queueTicket
#assert_proof_axioms queueValid
#assert_proof_axioms singleValid


-- Interleaved scans, misses in both domains, repeated tails, two reused slots.
namespace Example
def visits : List D := [0,1,1,0,1,0]
def mask : Mask := fun s t => if s = 0 then t != 1 else t != 0
def sample := queue mask visits 10 2 (fun i => if i = 0 then 1 else if i < 3 then 3 else 4)
  (singleCuts visits)

theorem accepted : sample.Valid := by
  unfold sample
  apply queueValid <;> decide

theorem computed :
    hits (scan visits) mask = [(0,0),(1,1),(1,2),(0,2)] ∧
    sample.tails = [1,1,2,2,3,4] ∧ sample.row ⟨2,by decide⟩ = 13 ∧
    sample.token ⟨3,by decide⟩ = 2 := by decide

theorem duplicate :
    ¬ (route [(0,0),(0,0)] (fun _ _ => true) (fun s => s.val*2)).Valid := by
  intro v
  exact (show ¬ ([0,0] : List Nat).Pairwise (· < ·) by decide) (v.order 0)

#assert_proof_axioms accepted
#assert_proof_axioms computed
#assert_proof_axioms duplicate
end Example

end CommVerify.DeepEP.Normal.Merge
