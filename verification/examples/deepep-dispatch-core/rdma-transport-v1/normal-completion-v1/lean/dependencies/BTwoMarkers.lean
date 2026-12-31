import BNoHistory

/-! If both measured stops are adjacent, the particular exchange is
of two real marking operations, with no artificial idle step. -/
namespace Q1.Progress.Native.Joint.Swap
open Routed (recorded)
open Observe (whole inspect)
variable {c e : D} {fuel : Nat}

theorem position (diff : c ≠ e) (ok : (inspect c fuel).reached = true) :
    ∃ i, (inspect c fuel).cut = i+1 ∧ Chosen whole c i ∧
      CreditBridge.Mark (whole.channel c) 0 0 i 4 := by
  obtain ⟨w,x,y,h⟩ := Observe.certifies diff ok
  have stamp := (h.before whole h.paths.tape.1).1
  have time := h.atFour
  rw [tape_length] at time
  exact ⟨_,time,stamp.installed.chosenAt.2.2,stamp.installed.marked.fresh⟩

structure Exchange (v w : Pair.Trace recorded) (i : Nat) : Prop where
  swapped : Swapped v w i
  v0 : CreditBridge.Mark (v.channel 0) 0 0 i 4
  v1 : CreditBridge.Mark (v.channel 1) 0 0 (i+1) 4
  w1 : CreditBridge.Mark (w.channel 1) 0 0 i 4
  w0 : CreditBridge.Mark (w.channel 0) 0 0 (i+1) 4
  active : Chosen v 0 i ∧ Chosen v 1 (i+1) ∧ Chosen w 1 i ∧ Chosen w 0 (i+1)
  same : v.state (i+2) = w.state (i+2)
  safe : Contract v ∧ Contract w
  finishes : Eventually (CompleteHistory v) ∧ Eventually (CompleteHistory w)

theorem both (left : (inspect 0 fuel).reached = true) (right : (inspect 1 fuel).reached = true)
    (adjacent : (inspect 0 fuel).cut + 1 = (inspect 1 fuel).cut) :
    ∃ i w, (inspect 0 fuel).cut = i+1 ∧ Exchange whole w i := by
  obtain ⟨i,t,a,m⟩ := position (by decide : (0 : D) ≠ 1) left
  obtain ⟨j,u,b,n⟩ := position (by decide : (1 : D) ≠ 0) right
  have same : j = i+1 := by omega
  subst j
  have diff : (whole.offer i).channel ≠ (whole.offer (i+1)).channel := by
    rw [a.select,b.select]; decide
  let w := swap whole i diff
  have h : Swapped whole w i := made _ diff
  have early := h.sooner b.select n
  have late := h.delayed a.select m
  have fair := Execute.fair recorded
  have other := h.fair.mp fair
  have init := h.init rfl
  obtain ⟨x,hx,idx⟩ := marked init (Nat.le_refl _) (Nat.lt_succ_self i) early
  obtain ⟨y,hy,idy⟩ := marked init (Nat.le_refl _) (Nat.lt_succ_self (i+1)) late
  have first := hx.installed.chosenAt.2.2
  have second := hy.installed.chosenAt.2.2
  rw [idx] at first
  rw [idy] at second
  exact ⟨i,w,t,h,m,n,early,late,⟨a,b,first,second⟩,(h.after (Nat.le_refl _)).symm,
    ⟨contract whole rfl fair,contract w init other⟩,
    ⟨(Execute.all recorded).2,((combined w init).2.2 other).2⟩⟩

#assert_proof_axioms position
#assert_proof_axioms both
end Q1.Progress.Native.Joint.Swap
