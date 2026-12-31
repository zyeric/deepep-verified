import EBSScan

/-! Replay the contiguous interval completed at one real batch store.
The finish of every ticket in the interval is this same report clock.
Retirement uses the actual total, even for a zero-length source. -/
namespace Q1.Progress.Output.Evening.Sender
open CommVerify.Readers (Credit)
open CommVerify.Readers.History (tick Action)
open CreditBridge.Lift (Aligned)

variable {g : Config} {r : R} {x y z : Book} {lo i n : Nat}
  {s : S} {b : Scanner} {p q : Ports}

theorem finishRange (start : x.done r = lo) (time : x.clock ≤ i)
    (bound : lo+n ≤ g.count) (mark : ∀ k, lo ≤ k → k < lo+n → g.finish r k = i) :
    ∃ y, Played g ((List.range' lo n).map (Action.complete r)) x y ∧
      y.cell = x.cell ∧ y.issues = x.issues ∧ y.seen = x.seen ∧ y.clock ≤ i+1 ∧
      y.done r = lo+n ∧ ∀ k, k ≠ r → y.done k = x.done k := by
  induction n with
  | zero => exact ⟨x,rfl,rfl,rfl,rfl,Nat.le_succ_of_le time,start,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨y,play,cell,issues,seen,clock,done,elsewhere⟩ :=
      ih (by omega) (fun k low high => mark k low (by omega))
    let t := lo+n
    let z : Book := { y with
      done := CommVerify.Completion.bind y.done r (t+1)
      clock := max y.clock (g.finish r t + 1) }
    have edge : tick g (.complete r t) y = some z := by
      have ok : y.done r = t ∧ t < g.count := ⟨done,by unfold t; omega⟩
      rw [tick,ite_eq_left ok]
    rw [List.range'_1_concat,List.map_append,List.map_singleton]
    refine ⟨z,join play (one edge),cell,issues,seen,?_,?_,?_⟩
    · change max y.clock (g.finish r (lo+n)+1) ≤ i+1
      rw [mark _ (by omega) (by omega)]
      exact Nat.max_le.mpr ⟨clock,Nat.le_refl _⟩
    · change CommVerify.Completion.bind y.done r (t+1) r = _
      rw [CommVerify.Completion.bind_same]
      exact Nat.add_assoc lo n 1
    · intro k diff
      change CommVerify.Completion.bind y.done r (t+1) k = _
      rw [CommVerify.Completion.bind_other _ _ _ _ diff,elsewhere k diff]

def interim (p q : Ports) : Ports := fun r => {q r with retired := (p r).retired}

theorem reportAligned {c : Credit 8} (h : Aligned s b c) (f : R → Nat) :
    Aligned s b {c with reported := f} :=
  ⟨h.issued,h.cursor,h.waiting,h.sample,h.exit⟩

theorem retireAligned {c : Credit 8} (h : Aligned s b c) (f : R → Bool) :
    Aligned s b {c with retired := f} :=
  ⟨h.issued,h.cursor,h.waiting,h.sample,h.exit⟩

theorem endorsement (h : View s b p x) (time : x.clock ≤ i)
    (known : ∀ k, (p k).report s ∈ x.seen k)
    (other : ∀ k, r ≠ k → (q k).report s = (p k).report s)
    (rise : (p r).report s ≤ (q r).report s)
    (live : (p r).report s < (q r).report s → (p r).retired = false)
    (bound : (q r).report s ≤ g.count)
    (mark : ∀ k, (p r).report s ≤ k → k < (q r).report s → g.finish r k = i) :
    ∃ y, Played g (block r ((p r).report s) ((q r).report s)) x y ∧
      View s b (interim p q) y ∧ y.clock ≤ i+1 ∧ y.issues = x.issues ∧
      (∀ k v, v ∈ x.seen k → v ∈ y.seen k) ∧ ∀ k, (q k).report s ∈ y.seen k := by
  rcases Nat.eq_or_lt_of_le rise with eq|lt
  · have same (k) : (q k).report s = (p k).report s := by
      by_cases diff : r = k
      · subst k; exact eq.symm
      exact other k diff
    rw [block,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))]
    exact ⟨x,rfl,⟨h.scan,fun k => (h.reported k).trans (same k).symm,h.retired,
      fun k => (h.done k).trans (same k).symm⟩,Nat.le_succ_of_le time,rfl,
      fun _ _ mem => mem,fun k => (same k).symm ▸ known k⟩
  · let lo := (p r).report s
    let hi := (q r).report s
    have size : lo + (hi-lo) = hi := Nat.add_sub_of_le (Nat.le_of_lt lt)
    obtain ⟨z,play,cell,issues,seen,clock,done,elsewhere⟩ :=
      finishRange (n := hi-lo) (g := g) (h.done r) time
        (Nat.le_trans (Nat.le_of_eq size) bound)
        (fun k low high => mark k low (Nat.lt_of_lt_of_eq high size))
    have value : z.done r = hi := done.trans size
    let y : Book := { z with
      cell := { z.cell with reported := CommVerify.Completion.bind z.cell.reported r hi }
      seen := CommVerify.Completion.bind z.seen r (hi :: z.seen r) }
    have edge : tick g (.report r hi) z = some y := by
      have ok : z.cell.retired r = false ∧ z.cell.reported r < hi := by
        rw [cell,h.retired,h.reported]
        exact ⟨live lt,lt⟩
      simp only [tick,ite_eq_left value.symm,Credit.report,ite_eq_left ok]
      rfl
    have aligned : Aligned s b z.cell := cell.symm ▸ h.scan
    rw [block,ite_eq_left lt]
    refine ⟨y,join play (one edge),⟨reportAligned aligned _,?_,?_,?_⟩,clock,issues,?_,?_⟩
    · intro k
      change CommVerify.Completion.bind z.cell.reported r hi k = (q k).report s
      by_cases eq : k = r
      · subst k; exact CommVerify.Completion.bind_same _ _ _
      rw [CommVerify.Completion.bind_other _ _ _ _ eq,cell,h.reported,other k (Ne.symm eq)]
    · intro k
      change z.cell.retired k = (p k).retired
      rw [cell,h.retired]
    · intro k
      change z.done k = (q k).report s
      by_cases eq : k = r
      · subst k; exact value
      rw [elsewhere k eq,h.done,other k (Ne.symm eq)]
    · intro k v mem
      change v ∈ CommVerify.Completion.bind z.seen r (hi :: z.seen r) k
      by_cases eq : k = r
      · subst k
        rw [CommVerify.Completion.bind_same,seen]
        exact List.mem_cons_of_mem _ mem
      rw [CommVerify.Completion.bind_other _ _ _ _ eq,seen]
      exact mem
    · intro k
      change (q k).report s ∈ CommVerify.Completion.bind z.seen r (hi :: z.seen r) k
      by_cases eq : k = r
      · subst k
        rw [CommVerify.Completion.bind_same]
        exact List.mem_cons_self
      rw [CommVerify.Completion.bind_other _ _ _ _ eq,seen,other k (Ne.symm eq)]
      exact known k

theorem departure (h : View s b (interim p q) x)
    (other : ∀ k, r ≠ k → (q k).retired = (p k).retired)
    (mono : (p r).retired = true → (q r).retired = true)
    (ended : (q r).retired = true → (q r).report s = g.count) :
    ∃ y, Played g (leave r (p r).retired (q r).retired) x y ∧
      View s b q y ∧ y.clock = x.clock ∧ y.issues = x.issues ∧ y.seen = x.seen := by
  by_cases diff : (p r).retired = false ∧ (q r).retired = true
  · let y : Book := {x with cell := {x.cell with retired := CommVerify.Completion.bind x.cell.retired r true}}
    have done := (h.done r).trans (ended diff.2)
    have ok := (h.retired r).trans diff.1
    have edge : tick g (.retire r) x = some y := by
      simp [tick,done,Credit.retire,ok,y]
    rw [leave,ite_eq_left diff]
    refine ⟨y,one edge,⟨retireAligned h.scan _,h.reported,?_,h.done⟩,rfl,rfl,rfl⟩
    intro k
    change CommVerify.Completion.bind x.cell.retired r true k = (q k).retired
    by_cases eq : k = r
    · subst k; rw [CommVerify.Completion.bind_same,diff.2]
    rw [CommVerify.Completion.bind_other _ _ _ _ eq,other k (Ne.symm eq)]
    exact h.retired k
  · rw [leave,ite_eq_right diff]
    refine ⟨x,rfl,⟨h.scan,h.reported,?_,h.done⟩,rfl,rfl,rfl⟩
    intro k
    rw [h.retired]
    change (p k).retired = (q k).retired
    by_cases eq : r = k
    · subst k
      cases ep : (p r).retired with
      | true => exact (mono ep).symm
      | false => exact (Bool.eq_false_iff.mpr (fun on => diff ⟨ep,on⟩)).symm
    exact (other k eq).symm

#assert_proof_axioms finishRange
#assert_proof_axioms endorsement
#assert_proof_axioms departure
end Q1.Progress.Output.Evening.Sender
