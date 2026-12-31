import LocalRoom

/-! Identify the actual grant in *any* successful extension when the
initial issued head is too small. An initially lagging row must have
a new store even if the vote later sees its retirement flag. -/
namespace InFlight
open ForwardCredit CommVerify CommVerify.Readers
open List
variable {n : Nat} {g : Spec n} {s t u : State n} {xs ys fs : List (Frame n)}
    {i q : Nat} {w : Warp} {r : Fin n}

theorem later (run : Run g s xs) (front : fs <+: xs ++ ys)
    (f : State n → Nat)
    (mono : ∀ {a b : State n} {x}, Reached g a → Step g a x b → f a ≤ f b)
    {a : Fin fs.length} (large : f s < f (fs.get a).after) : xs.length ≤ a.val := by
  apply Nat.le_of_not_gt
  intro before
  have earlier := afterBound run f mono ⟨a.val,before⟩
  have same : fs.get a = xs.get ⟨a.val,before⟩ := by
    simpa only [List.get_eq_getElem,List.getElem_append_left before] using front.getElem a.isLt
  rw [same] at large
  exact Nat.not_lt_of_ge earlier large

def report (g : Spec n) (r : Fin n) (s : State n) := (s.atRow g r).reported

theorem reportMono (valid : Valid g) (run : Reached g s) {op}
    (step : Step g s op t) : report g r s ≤ report g r t := by
  unfold report
  rw [← ((invariant valid run).aligned r).report,
    ← ((invariant valid (run.step ⟨_,step⟩)).aligned r).report]
  exact ((monotoneControl valid run step).2.2.2.2.2 r).1

/-- The position is in the same original clock, even for nested
prefixes ending at a vote before the close. -/
def Receipts (g : Spec n) (s : State n) (start : Nat) (fs : List (Frame n)) (q amount : Nat) :=
  ∀ r, ∃ k j, Vote g fs r amount k j ∧
    ∃ h, Cut g (fs.take j.val) r k h ∧
      (report g r s ≤ q → start ≤ h.val ∧ h.val < j.val ∧ j.val < fs.length)

theorem newStore (valid : Valid g) (run : Run g s xs) (front : fs <+: xs ++ ys)
    {amount : Nat} (enough : q < amount)
    (votes : ∀ r, ∃ k j, Vote g fs r amount k j) :
    Receipts g s xs.length fs q amount := by
  intro r
  obtain ⟨k,j,vote⟩ := votes r
  obtain ⟨h,cut⟩ := vote.source
  refine ⟨k,j,vote,h,cut,?_⟩
  intro slow
  have post : report g r ((fs.take j.val).get h).after = k := cut.2.2.2.2.1
  have large := Nat.lt_of_le_of_lt slow (Nat.lt_of_lt_of_le enough vote.covers)
  rw [←post] at large
  have lt := h.isLt
  simp only [List.length_take] at lt
  exact ⟨later run ((List.take_prefix j.val fs).trans front) (report g r)
    (fun a e => reportMono valid a e) large,by omega,j.isLt⟩

theorem requiredGrant (valid : Valid g) (run : Run g s xs) (seg : Segment g s t ys)
    (put : Step g t (.land w i) u) (short : s.issued + g.cap ≤ i) :
    let all := xs ++ ys
    let q := i - g.cap
    ∃ x a b c, Origin g all w (t.cache w) x a b c ∧
      xs.length ≤ a.val ∧ q < x.post.head ∧ x.pre.head + g.chunk ≤ x.post.head ∧
      Receipts g s xs.length (all.take a.val) q x.post.head := by
  intro all q
  have cap := valid.capacity
  have wraps : q + g.cap = i := Nat.sub_add_cancel (by omega)
  have prior : q < i := by omega
  have slot : q % g.cap = i % g.cap :=
    (Nat.add_mod_right q g.cap).symm.trans (congrArg (· % g.cap) wraps)
  have full : Run g t all := join run seg
  obtain ⟨x,a,b,c,src,hi,size,votes⟩ := authorized valid full put prior slot
  have post : x.post.head = (all.get a).after.issued := congrArg Credit.head src.post
  have paid : s.issued < (all.get a).after.issued := by omega
  have idx := later run (ys:=ys) (fs:=all) (List.prefix_refl _) State.issued
    (fun h edge => (monotoneControl valid h edge).2.1) (a:=a) paid
  exact ⟨x,a,b,c,src,idx,hi,size,newStore valid run (ys:=ys) (List.take_prefix a.val all) hi votes⟩

#assert_proof_axioms newStore
#assert_proof_axioms requiredGrant
#print axioms requiredGrant
end InFlight
