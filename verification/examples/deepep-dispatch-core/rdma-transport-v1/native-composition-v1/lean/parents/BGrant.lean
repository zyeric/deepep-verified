import BCache
import ControlOrder

/-! Provenance of a covering grant. The numeric sample is bounded by the
grant. Equality to the grant is a separate, stronger statement. -/
namespace Q1.Progress.Native
open Extra.Fifo (issued applied)
open N9.CoordinatorWindow.Projected (activeLane)
variable {a : Input} {u : Run a} {d : D} {s : S} {i j k n t m value : Nat}

theorem payGap (x : Scanner) (p : Q1.Progress.Ports) (obs : ScanRead)
    (higher : x.issued s < (x.tick p obs).issued s) :
    x.exited = false ∧ 8 ≤ x.cursor ∧ x.empty = false ∧
    x.sample (activeLane s) = some ((x.tick p obs).issued s) ∧
    x.issued s + 2 ≤ (x.tick p obs).issued s := by
  simp only [Scanner.tick] at higher ⊢
  split at higher
  · exact (Nat.lt_irrefl _ higher).elim
  · rename_i alive
    rw [ite_eq_right alive]
    split at higher
    · cases h : x.flags <;> simp [h,Scanner.visit,Scanner.observe] at higher
    · rename_i full
      rw [dite_eq_right full]
      simp only [Scanner.finish] at higher ⊢
      split at higher
      · exact (Nat.lt_irrefl _ higher).elim
      · rename_i notEmpty
        rw [ite_eq_right notEmpty]
        refine ⟨Bool.eq_false_iff.mpr alive,by omega,Bool.eq_false_iff.mpr notEmpty,?_⟩
        change x.issued s < x.paid s at higher
        change x.sample (activeLane s) = some (x.paid s) ∧ x.issued s + 2 ≤ x.paid s
        unfold Scanner.paid at higher ⊢
        cases sample : x.sample (activeLane s) with
        | none => simp [sample] at higher
        | some v =>
          simp only [sample,CommVerify.Readers.Credit.commitHead] at higher ⊢
          split at higher
          · rename_i pos
            rw [ite_eq_left pos]
            exact ⟨rfl,by omega⟩
          · exact (Nat.lt_irrefl _ higher).elim

theorem issueCause (step : Extra.Fifo.At (issued u d s) j m) :
    let x := (u.state j).scan d
    u.site j = .scan d ∧ x.exited = false ∧ 8 ≤ x.cursor ∧ x.empty = false ∧
      x.sample (activeLane s) = some m ∧ x.issued s + 2 ≤ m := by
  have f := frame (u.reached j) (u.step j)
  have act := (f.issued (d := d) (s := s) step.1).1
  have h : ((u.state j).scan d).issued s < ((u.state (j+1)).scan d).issued s := step.1
  have e : ((u.state (j+1)).scan d).issued s = m := step.2
  refine ⟨act,?_⟩
  rw [← e]
  rw [f.board,ite_eq_left act] at h ⊢
  exact payGap _ _ _ h

theorem realAmount (cold : u.state 0 = World.initial a)
    (step : Extra.Fifo.At (applied u d s) i m) : 2 ≤ m := by
  obtain ⟨_,j,_,issue,_⟩ := Extra.Fifo.credit u d s cold step
  have h := (issueCause issue).2.2.2.2.2
  omega

theorem neverOne (u : Run a) (cold : u.state 0 = World.initial a) (d s n) :
    applied u d s n ≠ 1 ∧ issued u d s n ≠ 1 := by
  have first : applied u d s 0 = 0 := by rw [Extra.Fifo.applied,cold]; rfl
  have base : issued u d s 0 = 0 := by rw [Extra.Fifo.issued,cold]; rfl
  constructor
  · intro eq
    obtain ⟨i,lt,lo,hi⟩ := Extra.Fifo.find (t := 0) (n := n) first (by omega)
    have high := realAmount cold (i := i) (d := d) (s := s)
      (m := applied u d s (i+1)) ⟨Nat.lt_of_le_of_lt lo hi,rfl⟩
    have upper : applied u d s (i+1) ≤ applied u d s n := ((u.grows lt).link d s).applied
    omega
  · intro eq
    obtain ⟨i,lt,lo,hi⟩ := Extra.Fifo.find (t := 0) (n := n) base (by omega)
    have high := (issueCause (u := u) (d := d) (s := s) (j := i)
      (m := issued u d s (i+1)) ⟨Nat.lt_of_le_of_lt lo hi,rfl⟩).2.2.2.2.2
    have upper : issued u d s (i+1) ≤ issued u d s n := ((u.grows lt).link d s).issued
    omega

structure Covering (u : Run a) (d : D) (s : S) (j i m value : Nat) : Prop where
  before : j < i
  scan : u.site j = .scan d
  issue : Extra.Fifo.At (issued u d s) j m
  unique : ∀ h, Extra.Fifo.At (issued u d s) h m → h = j
  threshold : issued u d s j + 2 ≤ m
  sample : ((u.state j).scan d).sample (activeLane s) = some m
  apply : u.site i = .apply d s
  amount : Extra.Fifo.At (applied u d s) i m
  lower : applied u d s i < value
  upper : value ≤ m
  tickets : ∀ q, q < m → ∀ r, Extra.Fifo.Ticket u d s r j q

theorem covering (cold : u.state 0 = World.initial a) (pos : 0 < value)
    (bound : value ≤ applied u d s n) :
    ∃ j i m, i < n ∧ Covering u d s j i m value := by
  have first : applied u d s 0 = 0 := by rw [Extra.Fifo.applied,cold]; rfl
  obtain ⟨i,lt,lo,hi⟩ := Extra.Fifo.find (t := value-1) (n := n) first (by omega)
  have amount : Extra.Fifo.At (applied u d s) i (applied u d s (i+1)) :=
    ⟨Nat.lt_of_le_of_lt lo hi,rfl⟩
  obtain ⟨act,j,prior,pay,scan,unique,tickets⟩ := Extra.Fifo.order u d s cold amount
  obtain ⟨_,_,_,_,read,gap⟩ := issueCause pay
  exact ⟨j,i,_,lt,prior,scan,pay,unique,gap,read,act,amount,by omega,by omega,tickets⟩

#assert_proof_axioms payGap
#assert_proof_axioms issueCause
#assert_proof_axioms realAmount
#assert_proof_axioms neverOne
#assert_proof_axioms covering
end Q1.Progress.Native
