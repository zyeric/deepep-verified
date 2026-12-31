import AHReverse

/-! A reset which issued zero credit is still a real close. Such a
reset between a vote and this bill would violate LastScan of exactly
that F2 vote. The argument never assumes a polling latency bound. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)


variable {charge mark amount : Nat} {l : Fin (col s xs).length}

theorem Occurs.sameScan (occ : Occurs u c d mark s fs v xs o t)
    (before : charge < mark) (adv : At (issued u d s) charge amount)
    (paid : During u c d charge xs l.val)
    (commit : ((col s xs).get l).action = .coord .close)
    {j : Fin ((col s xs).take l.val).length}
    (current : ForwardCredit.LastScan ((col s xs).take l.val) (((col s xs).take l.val).get j))
    (vote : During u c d i xs j.val)
    (site : (board u d i).cursor < 8) : Since u d i charge := by
  intro earlier le lt scan
  by_cases same : i = earlier
  · subst earlier; exact site
  apply Nat.lt_of_not_ge
  intro high
  have live : (board u d earlier).exited = false := Bool.eq_false_iff.mpr fun stop =>
    Bool.false_ne_true ((close u d s adv).2.1.symm.trans ((u.grows (Nat.le_of_lt lt)).exited d stop))
  have tagClose : expected u d s earlier = [.close] := by
    rw [expectedScan scan]
    simp [scanTags,live,Nat.not_lt_of_ge high]
  obtain ⟨z,span,action⟩ := occ.closeAt (Nat.lt_trans lt before) tagClose
  have prior := vote.strict span
    (columnLabel (j := z) (b := .close) (by rw [action]; simp [tag])) (by omega)
  have later := span.strict paid
    (columnLabel (j := l) (b := .close) (by rw [commit]; simp [tag])) lt
  let pos : Fin ((col s xs).take l.val).length := ⟨z.val,by rw [List.length_take]; exact Nat.lt_min.mpr ⟨later,z.isLt⟩⟩
  have path := (InFlight.Product.project occ.2.1 s).2.before_at l
  apply current _ (List.get_mem _ pos)
  · rw [ForwardCredit.timeAt path j,ForwardCredit.timeAt path pos]
    exact prior
  simpa [List.get_eq_getElem,pos] using action

def Choice (u : Run a) (d : D) (s : S) (r : R) (i k : Nat) (op : A) :=
  (op = .coord (.head r k) ∧ (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) ∧
    raw u d s r i = k) ∨
  (op = .coord (.flag r true) ∧ k = a.total d s ∧
    (u.state i).asks a (activeLane s) (u.site i) = some (.retired d r) ∧
    u.values i (.retired d r) (activeLane s) ≠ 0 ∧ ((u.state i).ports d r).retired = true)

theorem Occurs.choice (occ : Occurs u c d mark s fs v xs o t)
    {j : Fin ((col s xs).take l.val).length}
    (dec : Vote (spec a c d s) ((col s xs).take l.val) r amount k j) :
    ∃ i, i < mark ∧ During u c d i xs j.val ∧ RangeVote u d s r i k ∧
      Choice u d s r i k (((col s xs).take l.val).get j).action ∧
      ∃ b, LabelAt s xs j.val b := by
  have part : (col s xs).take l.val <+: col s xs := List.take_prefix _ _
  rcases dec.choice with head|⟨bit,_,eq⟩
  · have label := earlier (b := .head r k) (j := j) part (by rw [head]; simp [tag])
    obtain ⟨i,lt,span,mem⟩ := occ.reflect label
    obtain ⟨vote,hit⟩ := tells mem
    exact ⟨i,lt,span,vote,.inl ⟨head,hit⟩,_,label⟩
  · have label := earlier (b := .flag r true) (j := j) part (by rw [bit]; simp [tag])
    obtain ⟨i,lt,span,mem⟩ := occ.reflect label
    obtain ⟨vote,asked⟩ := tells mem rfl
    subst k
    exact ⟨i,lt,span,vote,.inr ⟨bit,rfl,asked⟩,_,label⟩

#assert_proof_axioms Occurs.sameScan
#assert_proof_axioms Occurs.choice
end Q1.Progress.CreditBridge.Lift
