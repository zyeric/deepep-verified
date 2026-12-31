import AHRows
import ScanReturns

/-! Scan evidence follows each source's actual active lane. A true flag
comes from the saved flag attempt. A false flag takes the later head
sample. No intervening close is allowed, including a zero-payment close. -/
namespace Q1.Progress.CreditBridge
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open Extra.Fifo

open CommVerify.Readers (Credit)
variable {a : Input} (u : Run a) (d : D) (s : S) {i j n m : Nat} {r : R}

abbrev board (n : Nat) := (u.state n).scan d

def raw (r : R) (i : Nat) :=
  min (u.values i (.report d r s) (activeLane s)) (report u d s r i)

def RangeVote (r : R) (i m : Nat) :=
  u.site i = .scan d ∧ (board u d i).cursor = r.val ∧
    m ≤ report u d s r i ∧
    (((u.state i).asks a (activeLane s) (u.site i) = some (.retired d r) ∧
      u.values i (.retired d r) (activeLane s) ≠ 0 ∧ ((u.state i).ports d r).retired = true)
     ∨ ((u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) ∧
      m ≤ raw u d s r i))

def Since (i n : Nat) :=
  ∀ j, i ≤ j → j < n → u.site j = .scan d → (board u d j).cursor < 8

def Voted (n : Nat) (r : R) (m : Nat) :=
  ∃ i, i < n ∧ RangeVote u d s r i m ∧ Since u d i n

def Lower (v : Option Nat) (m : Nat) :=
  ∀ k, v = some k → m ≤ k

private theorem merge {v : Option Nat} {h : Nat}
    (e : Lower (some (Credit.merge .minimum v h)) m) : Lower v m ∧ m ≤ h := by
  cases v with
  | none => exact ⟨by simp [Lower],e _ rfl⟩
  | some b =>
    have both : m ≤ min b h := e _ rfl
    exact ⟨by simpa [Lower] using (Nat.le_min.mp both).1,(Nat.le_min.mp both).2⟩

theorem Voted.next (v : Voted u d s n r m)
    (unclosed : u.site n = .scan d → (board u d n).cursor < 8) :
    Voted u d s (n+1) r m := by
  obtain ⟨i,lt,hit,old⟩ := v
  refine ⟨i,by omega,hit,fun j lo hi => ?_⟩
  by_cases e : j = n
  · subst j; exact unclosed
  exact old j lo (by omega)

theorem nowVote (hit : RangeVote u d s r n m) : Voted u d s (n+1) r m := by
  refine ⟨n,Nat.lt_succ_self _,hit,fun j lo hi _ => ?_⟩
  obtain rfl : n = j := by omega
  rw [hit.2.1]; exact r.isLt

structure Polling (n : Nat) (x : Scanner) : Prop where
  past : ∀ r : R, r.val < x.cursor → ∀ m, m ≤ a.total d s →
    Lower (x.sample (activeLane s)) m → Voted u d s n r m
  saved : ∀ r : R, r.val = x.cursor → ∀ f, x.flags = some f → f (activeLane s) = true →
    ∀ m, m ≤ a.total d s → Voted u d s n r m

theorem clear (n : Nat) (x : Scanner) (zero : x.cursor = 0) (off : x.flags = none) :
    Polling u d s n x := by
  constructor <;> simp [zero,off]

private theorem observe (v : Polling u d s i (board u d i))
    (site : u.site i = .scan d) (live : (board u d i).exited = false)
    (lo : (board u d i).cursor < 8) (empty : (board u d i).flags = none) :
    Polling u d s (i+1) ((board u d i).observe ((u.state i).ports d)
      (scanRead (u.values i) d) ⟨(board u d i).cursor,lo⟩) := by
  refine ⟨fun r lt m bd old => Voted.next u d s (v.past r lt m bd old) (fun _ => lo),?_⟩
  intro r eq f flags yes m bd
  have e : r = ⟨(board u d i).cursor,lo⟩ := Fin.ext eq
  subst r
  obtain rfl := Option.some.inj flags
  obtain ⟨seen,trueBit⟩ := Bool.and_eq_true_iff.mp yes
  have actual := (((u.sound i).endp d ⟨(board u d i).cursor,lo⟩).bounds.ended trueBit).2.2 s
  refine nowVote u d s ⟨site,rfl,Nat.le_trans bd (Nat.le_of_eq actual.symm),.inl ⟨?_,?_,trueBit⟩⟩
  · simp [World.asks,site,show ((u.state i).scan d).exited = false from live,
      show ((u.state i).scan d).cursor < 8 from lo,show ((u.state i).scan d).flags = none from empty]
  · exact of_decide_eq_true seen

private theorem visit (v : Polling u d s i (board u d i))
    (site : u.site i = .scan d) (live : (board u d i).exited = false)
    (lo : (board u d i).cursor < 8) {f} (held : (board u d i).flags = some f) :
    Polling u d s (i+1) ((board u d i).visit ((u.state i).ports d)
      (scanRead (u.values i) d) ⟨(board u d i).cursor,lo⟩ f) := by
  refine ⟨?_,by simp [Scanner.visit]⟩
  intro r lt m bd after
  change r.val < (board u d i).cursor+1 at lt
  let k : R := ⟨(board u d i).cursor,lo⟩
  have small : Lower ((board u d i).sample (activeLane s)) m ∧
      (f (activeLane s) = false → m ≤ raw u d s k i) := by
    simp only [Scanner.visit,scanRead,lane_source_active] at after
    cases flag : f (activeLane s) with
    | true => rw [ite_eq_left flag] at after; exact ⟨after,by simp⟩
    | false =>
      rw [ite_eq_right (by simp [flag])] at after
      exact ⟨(merge after).1,fun _ => (merge after).2⟩
  by_cases already : r.val < (board u d i).cursor
  · exact Voted.next u d s (v.past r already m bd small.1) (fun _ => lo)
  have eq : r.val = (board u d i).cursor := by omega
  cases flag : f (activeLane s) with
  | true => exact Voted.next u d s (v.saved r eq _ held flag m bd) (fun _ => lo)
  | false =>
    have bound : m ≤ raw u d s r i := by rw [show r = k from Fin.ext eq]; exact small.2 flag
    refine nowVote u d s ⟨site,eq.symm,Nat.le_trans bound (Nat.min_le_right _ _),
      .inr ⟨?_,bound⟩⟩
    simp [World.asks,site,show ((u.state i).scan d).exited = false from live,
      show ((u.state i).scan d).cursor = r.val from eq.symm,
      show ((u.state i).scan d).flags = some f from held,flag]

theorem polling (init : u.state 0 = World.initial a) (n : Nat)
    (live : (board u d n).exited = false) : Polling u d s n (board u d n) := by
  induction n with
  | zero => unfold board; rw [init]; exact clear u d s _ _ rfl rfl
  | succ n ih =>
    have on : (board u d n).exited = false := by
      cases h : (board u d n).exited
      · rfl
      exact False.elim (Bool.false_ne_true (live.symm.trans ((u.mono n).exited d h)))
    have v := ih on
    by_cases site : u.site n = .scan d
    · have next := Extra.scanStep d n site
      change board u d (n+1) = (board u d n).tick _ _ at next
      rw [next] at live ⊢
      by_cases lo : (board u d n).cursor < 8
      · cases b : (board u d n).flags with
        | none =>
          simp only [Scanner.tick,on,lo,b,Bool.false_eq_true,↓reduceIte]
          exact observe u d s v site on lo b
        | some f =>
          simp only [Scanner.tick,on,lo,b,Bool.false_eq_true,↓reduceIte]
          exact visit u d s v site on lo b
      · simp only [Scanner.tick,on,lo,Bool.false_eq_true,↓reduceIte,dite_false,Scanner.finish] at live ⊢
        split at live
        · contradiction
        · rename_i nonempty; rw [ite_eq_right nonempty]; exact clear u d s _ _ rfl rfl
    · have eq : board u d (n+1) = board u d n := Extra.scanFrame d n site
      rw [eq]
      exact ⟨fun r lt m bd h => Voted.next u d s (v.past r lt m bd h) (fun e => (site e).elim),
        fun r eq f hf yes m bd => Voted.next u d s (v.saved r eq f hf yes m bd)
          (fun e => (site e).elim)⟩

theorem close (rise : At (issued u d s) i m) :
    u.site i = .scan d ∧ (board u d i).exited = false ∧ (board u d i).cursor = 8 ∧
    (board u d i).sample (activeLane s) = some m ∧ issued u d s i + 2 ≤ m := by
  have site := paidByScan u d s i rise.1
  have next := Extra.scanStep d i site
  obtain ⟨inc,h⟩ := rise
  change (board u d i).issued s < ((u.state (i+1)).scan d).issued s at inc
  change ((u.state (i+1)).scan d).issued s = m at h
  rw [next] at inc h
  have bd : (board u d i).cursor ≤ 8 := (((u.sound i).scan d).columns s).cursorBound
  generalize eq : board u d i = b at bd ⊢
  change (board u d i).issued s < ((board u d i).tick _ _).issued s at inc
  change ((board u d i).tick _ _).issued s = m at h
  rw [eq] at inc h
  change u.site i = .scan d ∧ b.exited = false ∧ b.cursor = 8 ∧
    b.sample (activeLane s) = some m ∧ ((u.state i).scan d).issued s + 2 ≤ m
  rw [show (u.state i).scan d = b from eq]
  cases ex : b.exited with
  | true => simp [Scanner.tick,ex] at inc
  | false =>
    by_cases lo : b.cursor < 8
    · cases flag : b.flags <;> simp [Scanner.tick,ex,lo,flag,Scanner.observe,Scanner.visit] at inc
    simp only [Scanner.tick,ex,lo,↓reduceIte,Bool.false_eq_true,dite_false,Scanner.finish] at inc h
    split at inc
    · exact (Nat.lt_irrefl _ inc).elim
    rename_i empty
    rw [ite_eq_right empty] at h
    cases obs : b.sample (activeLane s) with
    | none => simp [Scanner.paid,obs] at inc
    | some k =>
      simp only [Scanner.paid,obs,Credit.commitHead] at inc h
      split at inc
      · rename_i threshold; rw [ite_eq_left threshold] at h
        have same : k = m := h
        exact ⟨site,rfl,by omega,by rw [same],by omega⟩
      · exact (Nat.lt_irrefl _ inc).elim

theorem ballot (init : u.state 0 = World.initial a) (rise : At (issued u d s) i m)
    (r : R) : Voted u d s i r m := by
  obtain ⟨_,on,cursor,sample,_⟩ := close u d s rise
  have high : m ≤ a.total d s := by
    rw [←rise.2]
    exact Nat.le_trans ((u.sound _).issued d r s)
      (Nat.le_trans (((u.sound _).endp d r).bound s) ((u.sound _).tailBound d s))
  apply (polling u d s init i on).past r (by rw [cursor]; exact r.isLt) m high
  intro k eq
  rw [sample] at eq
  exact Nat.le_of_eq (Option.some.inj eq)

#assert_proof_axioms polling
#assert_proof_axioms close
#assert_proof_axioms ballot
end Q1.Progress.CreditBridge
