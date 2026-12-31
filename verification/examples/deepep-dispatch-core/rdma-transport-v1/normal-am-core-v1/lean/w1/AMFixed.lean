import AMGaps

/-! Look only at the first fixed active instant strictly after each
sent issue. A completed issue has such an instant at the latest at
the matching take. An unfinished sent issue may have none. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Access)
open _root_.W2.Stream (Issue Event Posting Ended active deposit pull take)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {bound : Ended v → Nat}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "firstS" => raw u.bytes cold p Issue.start

def FixedAt (n : Nat) :=
  ∃ j : Event p, active base j ∧ Stationary p j ∧ stamp firstS j = n

def NextFixed (x : p.Written) (n : Nat) :=
  x.val.start < n ∧ FixedAt u cold p n ∧
    ∀ m, x.val.start < m → FixedAt u cold p m → n ≤ m

theorem fixedStart {j : Event p} (live : active base j) :
    FixedAt u cold p (stamp firstS j) := by
  by_cases still : Stationary p j
  · exact ⟨j,live,still,rfl⟩
  have post : ∃ x : p.Written, ∃ f, j = deposit p x f := Classical.byContradiction still
  obtain ⟨x,f,rfl⟩ := post
  exact ⟨pull p x.val f,pullLive u cold p x.val f,pullStill p x.val f,
    (pullStamp u cold p x.val f).trans
      (depositStamp u.bytes cold p Issue.start x f).symm⟩

theorem fixedEnd (e : Ended v) : FixedAt u cold p e.last := by
  refine ⟨take p e (.x 0),?_,?_,?_⟩
  · change Access.read ≠ .other
    decide
  · rintro ⟨x,f,h⟩
    cases h
  change 2*e.last / 2 = e.last
  omega

theorem firstFixed (x : p.Written) :
    ∀ n, x.val.start < n → FixedAt u cold p n →
      ∃ m, NextFixed u cold p x m ∧ m ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lt point
    by_cases earlier : ∃ k, k < n ∧ x.val.start < k ∧ FixedAt u cold p k
    · obtain ⟨k,kn,after,activeAt⟩ := earlier
      obtain ⟨m,nextAt,le⟩ := ih k kn after activeAt
      exact ⟨m,nextAt,Nat.le_trans le (Nat.le_of_lt kn)⟩
    exact ⟨n,⟨lt,point,fun m after present =>
      Nat.le_of_not_lt (fun before => earlier ⟨m,before,after,present⟩)⟩,Nat.le_refl _⟩

theorem nextUnique (x : p.Written) {m n : Nat}
    (first : NextFixed u cold p x m) (second : NextFixed u cold p x n) : m = n :=
  Nat.le_antisymm (first.2.2 n second.1 second.2.1) (second.2.2 m first.1 first.2.1)

theorem gapNext_iff :
    ClearUntil u cold p bound ↔
      ∀ x n, NextFixed u cold p x n → EndsBy p bound x n := by
  constructor
  · intro gap x n nextAt
    obtain ⟨j,live,still,eq⟩ := nextAt.2.1
    have check := gap x j live still
    rw [eq] at check
    exact check nextAt.1
  intro test x j live still lt
  obtain ⟨m,first,le⟩ := firstFixed u cold p x _ lt ⟨j,live,still,rfl⟩
  obtain ⟨e,eq,lo⟩ := test x m first
  exact ⟨e,eq,Nat.le_trans lo le⟩

/-- In particular, every later unsent copy is ruled out too. -/
def LastIfOpen :=
  ∀ x : p.Written, (∀ e : Ended v, e.issue ≠ x.val) →
    ∀ n, FixedAt u cold p n → n ≤ x.val.start

theorem gapEnds_iff :
    ClearUntil u cold p bound ↔
      (∀ e : Ended v, ∃ n, NextFixed u cold p (p.done e) n ∧ bound e ≤ n ∧ n ≤ e.last) ∧
      LastIfOpen u cold p := by
  rw [gapNext_iff]
  constructor
  · intro test
    constructor
    · intro e
      obtain ⟨n,first,le⟩ := firstFixed u cold p (p.done e) e.last e.after (fixedEnd u cold p e)
      obtain ⟨f,key,low⟩ := test (p.done e) n first
      have eq := f.key e key
      rw [eq] at low
      exact ⟨n,first,low,le⟩
    intro x none n present
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨k,first,_⟩ := firstFixed u cold p x n lt present
    obtain ⟨e,key,_⟩ := test x k first
    exact none e key
  rintro ⟨done,unfinished⟩ x n first
  by_cases has : ∃ e : Ended v, e.issue = x.val
  · obtain ⟨e,key⟩ := has
    have eq : p.done e = x := Subtype.ext key
    obtain ⟨k,other,lo,_⟩ := done e
    rw [eq] at other
    rw [nextUnique u cold p x other first] at lo
    exact ⟨e,key,lo⟩
  have none : ∀ e : Ended v, e.issue ≠ x.val := fun e eq => has ⟨e,eq⟩
  exact (Nat.not_lt_of_ge (unfinished x none n first.2.1) first.1).elim

theorem byReadNext_iff :
    (∃ R, Works u cold p (ByRead p) R) ↔
      (∀ e : Ended v, NextFixed u cold p (p.done e) e.last) ∧ LastIfOpen u cold p := by
  rw [byReadGap_iff,gapEnds_iff]
  constructor
  · rintro ⟨done,tail⟩
    refine ⟨?_,tail⟩
    intro e
    obtain ⟨n,first,lo,hi⟩ := done e
    rw [Nat.le_antisymm hi lo] at first
    exact first
  rintro ⟨done,tail⟩
  exact ⟨fun e => ⟨e.last,done e,Nat.le_refl _,Nat.le_refl _⟩,tail⟩

theorem strictNext_iff :
    (∃ R, Works u cold p (Delay p) R) ↔
      (∀ e : Ended v, NextFixed u cold p (p.done e) (e.last-1) ∨
        NextFixed u cold p (p.done e) e.last) ∧ LastIfOpen u cold p := by
  rw [strictGap_iff,gapEnds_iff]
  constructor
  · rintro ⟨done,tail⟩
    refine ⟨?_,tail⟩
    intro e
    obtain ⟨n,first,lo,hi⟩ := done e
    change e.last-1 ≤ n at lo
    by_cases eq : n = e.last
    · rw [eq] at first
      exact .inr first
    have prior : n = e.last-1 := by omega
    rw [prior] at first
    exact .inl first
  rintro ⟨done,tail⟩
  refine ⟨?_,tail⟩
  intro e
  rcases done e with left|right
  · exact ⟨e.last-1,left,Nat.le_refl _,Nat.sub_le _ _⟩
  exact ⟨e.last,right,Nat.sub_le _ _,Nat.le_refl _⟩

#assert_proof_axioms fixedStart
#assert_proof_axioms fixedEnd
#assert_proof_axioms firstFixed
#assert_proof_axioms nextUnique
#assert_proof_axioms gapNext_iff
#assert_proof_axioms gapEnds_iff
#assert_proof_axioms byReadNext_iff
#assert_proof_axioms strictNext_iff
#print axioms byReadNext_iff
#print axioms strictNext_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
