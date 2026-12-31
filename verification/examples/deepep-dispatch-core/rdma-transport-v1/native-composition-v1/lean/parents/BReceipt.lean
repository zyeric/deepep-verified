import BVote
import BBacking

/-! Same read, same grant and scan, and the exact crossing for each row
of every older generation. The read can legitimately be below the grant. -/
namespace Q1.Progress.Native.Joint
open Extra.Fifo (applied issued)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v z b e N : Nat}

structure Receipt (u : Run a) (d : D) (s : S) (t n j i h v m : Nat) : Prop where
  actual : Witness u d s t n j i h v m
  lastRead : ∀ b, h < b → b ≤ n → ¬ CreditBridge.Request u d s (Input.warp t) b
  sampled : CreditBridge.Sampled u d s (Input.warp t) h (cache u d s t (n+1))
  positive : 0 < cache u d s t (n+1)
  precise : (∃ f, f < h ∧ Extra.Fifo.At (applied u d s) f (cache u d s t (n+1))) →
    m = cache u d s t (n+1)
  rows : ∀ q, q < a.ticket d s t → q%4 = a.ticket d s t%4 →
    CreditBridge.Authority u d s t n q ∧ q < cache u d s t (n+1) ∧
    CreditBridge.Paid u d s q h (cache u d s t (n+1)) ∧
    ∀ r, ∃ p l b e z k, Ballot u d s r q m j p l b e z k

theorem receipt (cold : u.state 0 = World.initial a)
    (ok : CreditBridge.HistorySafe u N) (early : n < N)
    (pack : Packed (u.state n) (u.state (n+1)) s t)
    (hit : t ∈ a.tokens d s) (big : 4 ≤ a.ticket d s t) :
    ∃ j i h v m, Receipt u d s t n j i h v m := by
  let root := a.ticket d s t - 4
  have small : root < a.ticket d s t := by unfold root; omega
  have same : root%4 = a.ticket d s t%4 := by unfold root; omega
  have auth := ok.packing n early s t pack d hit root small same
  obtain ⟨h,val,le,sample,last,held,paid⟩ := auth.history
  have value : cache u d s t (n+1) = val := held (n+1) (by omega) (Nat.le_refl _)
  subst val
  obtain ⟨v,warp,read⟩ := sameRequest.mp sample.1
  obtain ⟨j,i,m,ih,cover,_⟩ := coverOf cold paid
  have before : m ≤ applied u d s h := by
    have grant : applied u d s (i+1) ≤ applied u d s h := ((u.grows ih).link d s).applied
    rw [cover.amount.2] at grant
    exact grant
  have w : Witness u d s t n j i h v m :=
    ⟨cover,⟨ih,le⟩,warp,read,sample.2.2.1,held,pack,hit,auth.permits,before⟩
  have positive : 0 < cache u d s t (n+1) := Nat.lt_of_le_of_lt (Nat.zero_le _) paid.positive
  refine ⟨j,i,h,v,m,w,last,sample,positive,?_,?_⟩
  · rintro ⟨f,_,rise⟩
    have cross : Extra.Fifo.Cross (applied u d s) f (cache u d s t (n+1)-1) := by
      obtain ⟨lo,eq⟩ := rise
      exact ⟨by omega,by omega⟩
    have actual : Extra.Fifo.Cross (applied u d s) i (cache u d s t (n+1)-1) := by
      have lo := cover.lower
      have high := cover.upper
      exact ⟨by omega,by rw [cover.amount.2]; omega⟩
    have eq := Extra.Fifo.once (f := applied u d s)
      (fun _ _ ge => ((u.grows ge).link d s).applied) cross actual
    subst f
    exact cover.amount.2.symm.trans rise.2
  · intro q old slot
    have permits := ok.packing n early s t pack d hit q old slot
    have less := (w.allReaders cold q old slot).2.1
    have bill := CreditBridge.paid u d s cold less sample.2.2.2.1
    obtain ⟨j',i',m',_,sameBill,each⟩ := coverOf cold bill
    obtain ⟨rfl,rfl,rfl⟩ := uniqueCover cover sameBill
    exact ⟨permits,less,bill,each⟩

theorem Receipt.exact (out : Receipt u d s t n j i h v m) (agree : Backed u N) (lt : n < N) :
    m = cache u d s t (n+1) := out.actual.exact agree lt

theorem Receipt.unique (out : Receipt u d s t n j i h v m) {j' i' h' v' m' : Nat}
    (other : Receipt u d s t n j' i' h' v' m') :
    j = j' ∧ i = i' ∧ h = h' ∧ v = v' ∧ m = m' := by
  obtain ⟨a,b,c⟩ := uniqueCover out.actual.cover other.actual.cover
  have eq : h = h' := by
    rcases Nat.lt_trichotomy h h' with lt|e|gt
    · exact (out.lastRead h' lt other.actual.clocks.2 other.sampled.1).elim
    · exact e
    · exact (other.lastRead h gt out.actual.clocks.2 out.sampled.1).elim
  subst h'
  have site := out.actual.asked.site.symm.trans other.actual.asked.site
  exact ⟨a,b,rfl,(Site.start.inj site).2,c⟩

#assert_proof_axioms receipt
#assert_proof_axioms Receipt.exact
#assert_proof_axioms Receipt.unique
end Q1.Progress.Native.Joint
