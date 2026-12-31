import F2Votes

namespace ForwardCredit
open CommVerify CommVerify.Readers

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {w : Warp} {q i : Nat}

/-- All rows belong to this same scan, and the report is earlier than
the actual vote on each row. Retired rows were skipped by seeing true,
not by pretending that the coordinator also read their report. -/
structure Vote (g : Spec n) (fs : List (Frame n)) (r : Fin n) (amount k : Nat)
    (j : Fin fs.length) : Prop where
  current : LastScan fs (fs.get j)
  choice : (fs.get j).action = .coord (.head r k) ∨
    (fs.get j).action = .coord (.flag r true) ∧ (fs.get j).before.book.cell.retired r = true ∧
      k = g.count
  covers : amount ≤ k
  source : ∃ a, Cut g (fs.take j.val) r k a

theorem payment (valid : Valid g) (run : Run g s fs)
    (step : Step g s (.coord .close) t) (advance : s.issued < t.issued) :
    s.issued + g.chunk ≤ t.issued ∧ ∀ r, ∃ k j, Vote g fs r t.issued k j := by
  obtain ⟨sample,full,openScan,inc⟩ := advanced valid step advance
  have pos : 0 < t.issued := Nat.lt_of_le_of_lt (Nat.zero_le _) advance
  refine ⟨inc,fun r => ?_⟩
  obtain ⟨a,mem,enough,last⟩ := votes run openScan r (by rw [full]; exact r.isLt)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  have vote := run.edge_at j
  rcases enough with flag|⟨v,k,same,lower,head⟩
  · rw [flag] at vote
    obtain ⟨bit,_,_,final⟩ := trueFlag valid (run.before_at j) vote
    obtain ⟨_,a,b,c,d,e,f,_⟩ := (invariant valid (run.reachable.step ⟨_,step⟩)).bounds r
    have le : t.issued ≤ g.count := by omega
    exact ⟨g.count,j,last,.inr ⟨flag,bit,rfl⟩,le,final.resolve_left (by omega)⟩
  · rw [head] at vote
    have low : t.issued ≤ k := by
      rw [Option.some.inj (sample.symm.trans same)]
      exact lower
    exact ⟨k,j,last,.inl head,low,(sampled valid (run.before_at j) vote).resolve_left (by omega)⟩

/-- Same issue, same application, same observed credit and same scan
for every row and every older ticket below the paid prefix. -/
theorem authorized (valid : Valid g) (run : Run g s fs) (write : Step g s (.land w i) t)
    (old : q < i) (slot : q % g.cap = i % g.cap) :
    ∃ x a b c, Origin g fs w (s.cache w) x a b c ∧ q < x.post.head ∧
      x.pre.head + g.chunk ≤ x.post.head ∧
      ∀ r, ∃ k j, Vote g (fs.take a.val) r x.post.head k j := by
  obtain ⟨x,a,b,c,src,gt,_⟩ := admission valid run write old slot
  have issued := run.edge_at a
  rw [src.commit] at issued
  have adv := ((History.valid valid.positive (history valid (run.before_at b))).saved
    x src.fromIssue).advances
  rw [src.pre,src.post] at adv
  refine ⟨x,a,b,c,src,gt,?_⟩
  rw [src.pre,src.post]
  exact payment valid (run.before_at a) issued adv

#assert_proof_axioms payment
#assert_proof_axioms authorized
#print axioms authorized
end ForwardCredit
