import BCrossPast

namespace Q1.Progress.Native.Joint.CommonPast
open Extra.Fifo (applied issued Cross)
variable {a : Input} {u v : Run a} {d : D} {s : S}
variable {N j i h m n t w j' i' h' m' w' value : Nat}

theorem crossing (x : Covering u d s j i m value) : Cross (applied u d s) i (value-1) := by
  have lo := x.lower
  have hi := x.upper
  exact ⟨by omega,by rw [x.amount.2]; omega⟩

theorem grant (e : CommonPast u v N)
    (x : Covering u d s j i m value) (early : i < N)
    (y : Covering v d s j' i' m' value) : j = j' ∧ i = i' ∧ m = m' := by
  have atI (k) (le : k ≤ N) : applied u d s k = applied v d s k := by
    rw [Extra.Fifo.applied,e.states k le]; rfl
  have atJ (k) (le : k ≤ N) : issued u d s k = issued v d s k := by
    rw [Extra.Fifo.issued,e.states k le]; rfl
  have eq := Extra.Fifo.once (f := applied v d s)
    (fun _ _ le => ((v.grows le).link d s).applied)
    (crossPast atI early (crossing x)) (crossing y)
  subst i'
  have amt := x.amount.2.symm.trans ((atI (i+1) early).trans y.amount.2)
  subst m'
  exact ⟨y.unique _ (paidPast atJ (Nat.lt_trans x.before early) x.issue),rfl,rfl⟩

theorem receiptEq (e : CommonPast u v N)
    (x : Receipt u d s t n j i h w m) (early : n < N)
    (y : Receipt v d s t n j' i' h' w' m') :
    j = j' ∧ i = i' ∧ h = h' ∧ w = w' ∧ m = m' := by
  have clock := x.actual.clocks
  have clock' := y.actual.clocks
  have old := x.actual.cover
  rw [cache,e.states (n+1) early] at old
  obtain ⟨eq,app,amt⟩ := e.grant old (by omega) y.actual.cover
  have same : h = h' := by
    rcases Nat.lt_trichotomy h h' with lt|eq|gt
    · exact (x.lastRead h' lt clock'.2 (e.symm.request (by omega : h' < N) y.sampled.1)).elim
    · exact eq
    · exact (y.lastRead h gt clock.2 (e.request (by omega : h < N) x.sampled.1)).elim
  subst h'
  have site := x.actual.asked.site.symm.trans ((e.sites (by omega : h < N)).trans y.actual.asked.site)
  exact ⟨eq,app,rfl,(Site.start.inj site).2,amt⟩

variable {B : Launch} {c : D} {z z' : Run (B.slice c)} {q M : Nat} {x y : Stamp}
theorem epochEq (e : CommonPast z z' N)
    (old : Epoch B c z d s q N x) (later : Epoch B c z' d s q M y) : x = y := by
  cases x; cases y
  obtain ⟨a,b,c,d⟩ := e.install old.installed old.marked later.installed
  simp only at a b c d
  subst_vars
  have steps := old.aligned
  simp only at steps
  obtain ⟨a,b,c,d,f⟩ := e.receiptEq old.paid.bill (by simp only; omega) later.paid.bill
  simp only at a b c d f
  subst_vars
  rfl

#assert_proof_axioms crossing
#assert_proof_axioms grant
#assert_proof_axioms receiptEq
#assert_proof_axioms epochEq
end Q1.Progress.Native.Joint.CommonPast
