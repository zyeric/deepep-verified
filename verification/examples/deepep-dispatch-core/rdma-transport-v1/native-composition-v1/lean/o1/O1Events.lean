import O1Cursor

/-! Invert a crossed prefix, retaining even the invisible gaps in the
owner's journal. No simultaneous observations and no fairness are needed. -/
namespace Q1.Progress.Output
open N9.ForwarderBatch (Inputs State Event Step)
open ForwardCredit (View view Change)
open Extra.Fifo (Cross once)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {q j i n : Nat}

private theorem inspectEvent {v w : View} {ev : Event}
    (edge : Change (a.cfg d r) s v ev w) (lo : v.inspected ≤ q) (hi : q < w.inspected) :
    ev = .inspect s q (q%4) ((a.cfg d r).mask s q) := by
  cases edge <;> simp_all [View.inspected] <;> try omega
  all_goals have eq : q = v.safe := by omega
            simp [eq,Input.cfg]

theorem inspectAt (x : Cross (seen u d r s) i q) :
    u.event d r i = some (.inspect s q (q%4) ((a.cfg d r).mask s q)) := by
  rcases change u d r s i with eq | ⟨ev,h,step⟩
  · have ne := Nat.ne_of_lt (Nat.lt_of_le_of_lt x.1 x.2)
    exact (ne (congrArg View.inspected eq)).elim
  · rw [h,inspectEvent step x.1 x.2]

private theorem decisionEvent {v w : View} {ev : Event}
    (edge : Change (a.cfg d r) s v ev w) (lo : v.copied ≤ q) (hi : q < w.copied) :
    ((a.cfg d r).routed s q = false ∧ ev = .skip s q) ∨
    ((a.cfg d r).routed s q = true ∧ ∃ k, ev = .copyToNvl s q k) := by
  cases edge <;> simp_all [View.copied] <;> try omega
  all_goals have eq : q = v.safe := by omega
            simp_all

theorem decideAt (x : Cross (chose u d r s) i q) :
    ((a.cfg d r).routed s q = false ∧ u.event d r i = some (.skip s q)) ∨
    ((a.cfg d r).routed s q = true ∧ Copy u d r s q (issued u d r i) i) := by
  rcases change u d r s i with eq | ⟨ev,h,step⟩
  · have ne := Nat.ne_of_lt (Nat.lt_of_le_of_lt x.1 x.2)
    exact (ne (congrArg View.copied eq)).elim
  · rcases decisionEvent step x.1 x.2 with ⟨off,rfl⟩|⟨on,slot,rfl⟩
    · exact .inl ⟨off,h⟩
    · have eq := (copyStep h).2.2.2.2.2.1
      exact .inr ⟨on,by rw [← eq]; exact h,rfl⟩

private theorem closeEvent {v w : View} {ev : Event}
    (edge : Change (a.cfg d r) s v ev w) (lo : v.safe ≤ q) (hi : q < w.safe)
    (on : (a.cfg d r).routed s q = true) : ev = .fullWait s q := by
  cases edge <;> (try simp_all) <;> try omega
  all_goals have eq : q = v.safe := by omega
            simp_all

theorem waitAt (x : Cross (closed u d r s) i q) (on : (a.cfg d r).routed s q = true) :
    u.event d r i = some (.fullWait s q) := by
  rcases change u d r s i with eq | ⟨ev,h,step⟩
  · have ne := Nat.ne_of_lt (Nat.lt_of_le_of_lt x.1 x.2)
    exact (ne (congrArg View.safe eq)).elim
  · rw [h,closeEvent step x.1 x.2 on]

theorem issuedAt (x : Cross (issued u d r) i j) : ∃ s q, Copy u d r s q j i := by
  have up := Nat.lt_of_le_of_lt x.1 x.2
  cases log : u.event d r i with
  | none => exact (Nat.ne_of_lt up (congrArg State.nvlTail (u.ignored log).symm)).elim
  | some ev =>
    have inversion {v w : State} (h : Step (a.cfg d r) v ev w)
        (lo : v.nvlTail ≤ j) (hi : j < w.nvlTail) :
        ∃ s q, ev = .copyToNvl s q (j%4) ∧ v.nvlTail = j := by
      cases h <;> simp [State.inspected,State.reported,State.polled,State.selected,Input.cfg] at * <;> try omega
      all_goals have eq : v.nvlTail = j := by omega
                simp [eq]
    obtain ⟨s,q,event,idx⟩ := inversion (u.emitted log) x.1 x.2
    exact ⟨s,q,by rw [log,event],idx⟩

theorem postedAt (x : Cross (posted u d r) i j) :
    u.event d r i = some (.publishNvl (issued u d r i)) ∧
    (u.owner d r i).phase = .publish ∧ posted u d r (i+1) = issued u d r i := by
  have up := Nat.lt_of_le_of_lt x.1 x.2
  cases log : u.event d r i with
  | none => exact (Nat.ne_of_lt up (congrArg State.nvlPublished (u.ignored log).symm)).elim
  | some ev =>
    have inversion {v w : State} (h : Step (a.cfg d r) v ev w)
        (lt : v.nvlPublished < w.nvlPublished) :
        ev = .publishNvl v.nvlTail ∧ v.phase = .publish ∧ w.nvlPublished = v.nvlTail := by
      cases h <;> simp_all [State.inspected,State.selected,State.reported,State.polled]
    obtain ⟨e,p,t⟩ := inversion (u.emitted log) up
    exact ⟨congrArg some e,p,t⟩

variable (cold : u.state 0 = World.initial a)
include cold

theorem copyOfIssued (lt : j < issued u d r n) :
    ∃ i s q, i < n ∧ Copy u d r s q j i := by
  have start : issued u d r 0 = 0 := by rw [issued,Run.owner,cold]; rfl
  obtain ⟨i,h,x⟩ := Extra.Fifo.find start lt
  obtain ⟨s,q,copy⟩ := issuedAt x
  exact ⟨i,s,q,h,copy⟩

theorem decision (lt : q < chose u d r s n) :
    ∃ i, i < n ∧ Cross (chose u d r s) i q ∧
      (((a.cfg d r).routed s q = false ∧ u.event d r i = some (.skip s q)) ∨
       ((a.cfg d r).routed s q = true ∧ Copy u d r s q (issued u d r i) i)) := by
  have start : chose u d r s 0 = 0 := by rw [chose,Run.owner,cold]; rfl
  obtain ⟨i,h,x⟩ := Extra.Fifo.find start lt
  exact ⟨i,h,x,decideAt x⟩

theorem Copy.inspect (h : Copy u d r s q j i) :
    ∃ b, b < i ∧ Cross (seen u d r s) b q ∧
      u.event d r b = some (.inspect s q (q%4) ((a.cfg d r).mask s q)) := by
  have start : seen u d r s 0 = 0 := by rw [seen,Run.owner,cold]; rfl
  have lt : q < seen u d r s i := by rw [(copyStep h.event).2.2.2.1]; omega
  obtain ⟨b,hb,x⟩ := Extra.Fifo.find start lt
  exact ⟨b,hb,x,inspectAt x⟩

theorem Copy.waited {p} (h : Copy u d r s q j i) (pub : Cross (posted u d r) p j) :
    ∃ k, i < k ∧ k < p ∧ Cross (closed u d r s) k q ∧
      u.event d r k = some (.fullWait s q) := by
  obtain ⟨_,phase,tail⟩ := postedAt pub
  have ij := crosses (issuedMono u d r) h.output (Nat.lt_of_lt_of_eq pub.2 tail)
  have complete : q < closed u d r s p := by
    have le := (monotone u d r s).2.1 (i+1) p ij
    have eq : chose u d r s p = closed u d r s p := by simp [chose,closed,view,phase,View.copied]
    exact Nat.lt_of_lt_of_le h.input.2 (Nat.le_trans le (Nat.le_of_eq eq))
  have start : closed u d r s 0 = 0 := by rw [closed,Run.owner,cold]; rfl
  obtain ⟨k,hk,x⟩ := Extra.Fifo.find start complete
  have wait := waitAt x h.hit
  refine ⟨k,?_,hk,x,wait⟩
  have old := (copyStep h.event).2.2.2.2.1
  have ge : i ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have le := (monotone u d r s).2.2 (k+1) i lt
    exact Nat.not_lt_of_ge (Nat.le_of_eq old) (Nat.lt_of_lt_of_le x.2 le)
  exact Nat.lt_of_le_of_ne ge fun eq => by subst k; simp [h.event] at wait

#assert_proof_axioms Copy.waited
#assert_proof_axioms decision
#assert_proof_axioms copyOfIssued
end Q1.Progress.Output
