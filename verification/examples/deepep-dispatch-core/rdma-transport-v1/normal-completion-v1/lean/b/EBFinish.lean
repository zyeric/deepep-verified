import O1Path
import ParamAdmission

/-! A finite prefix determines every positive receive endpoint. The
earliest crossing is unique even when several rows finish in a tick. -/
namespace Q1.Progress.Output.Evening.Receive
open CommVerify.DeepEP.Normal
open Extra.Fifo (Cross once)
open scoped Classical
variable {a : Input} {u : Run a} {d : D} {r : R} {i j k m n : Nat}

noncomputable def stop (u : Run a) (d : D) (r : R) (n j : Nat) :=
  if h : ∃ i, i < n ∧ Cross (taken u d r) i j then taken u d r (h.choose+1) else 0

theorem atFinish (hi : i < n) (x : Cross (taken u d r) i j) :
    stop u d r n j = taken u d r (i+1) := by
  have h : ∃ k, k < n ∧ Cross (taken u d r) k j := ⟨i,hi,x⟩
  rw [stop,dite_eq_left h,once (takenMono u d r) h.choose_spec.2 x]

theorem atCut (cold : u.state 0 = World.initial a) (le : i ≤ n) (nonzero : 0 < taken u d r i) :
    stop u d r n (taken u d r i - 1) = taken u d r i := by
  have init : taken u d r 0 = 0 := by rw [taken,cold]; rfl
  obtain ⟨f,lt,x⟩ := Extra.Fifo.find init (show taken u d r i - 1 < taken u d r i by omega)
  rw [atFinish (Nat.lt_of_lt_of_le lt le) x]
  have left := x.2
  have right := takenMono u d r (f+1) i lt
  omega

def returned (u : Run a) (d : D) (r : R) (i : Nat) := ((u.state i).endp d r).window.head

private theorem keeps {x : Endpoint} {pub : S → Nat} {op : PortOp} :
    let y := x.tick a d r pub op
    y.window.head = x.window.head ∨ y.window.head = y.window.done := by
  have write (p : N9.Batching.Policy) (f : N9.ForwarderBatch.State) :
      (x.write p f).window.head = x.window.head := by
    simp only [Endpoint.write]; split <;> rfl
  dsimp only
  cases op with
  | rest => exact .inl rfl
  | run | waitCopy =>
    simp only [Endpoint.tick,Endpoint.go]
    split <;> first | exact .inl rfl | exact .inl (write _ _)
  | receive => simp only [Endpoint.tick]; split <;> exact .inl rfl
  | finishRead =>
    simp only [Endpoint.tick]
    split
    · exact .inl rfl
    · simp only [N9.Batching.pull]; split
      · exact .inr rfl
      · exact .inl rfl

theorem headDone (cold : u.state 0 = World.initial a) (d r i) :
    ∃ k, k ≤ i ∧ taken u d r k = returned u d r i := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,by rw [taken,returned,cold];rfl⟩
  | succ i ih =>
    have step : returned u d r (i+1) = returned u d r i ∨
        returned u d r (i+1) = taken u d r (i+1) := by
      rw [returned,taken,tick]
      exact keeps
    rcases step with same|now
    · obtain ⟨k,le,eq⟩ := ih
      exact ⟨k,by omega,eq.trans same.symm⟩
    · exact ⟨i+1,Nat.le_refl _,now.symm⟩

theorem partition (cold : u.state 0 = World.initial a) (lt : j < taken u d r n) :
    let b := stop u d r n j
    j < b ∧ b ≤ taken u d r n ∧ b ≤ j+4 ∧
      (j+1 < b → stop u d r n (j+1) = b) ∧
      ∃ l f, l < f ∧ f < n ∧ Start u d r l b ∧ Cross (taken u d r) f j ∧
        b = taken u d r (f+1) := by
  obtain ⟨s,q,g,i,k,p,l,f,fn,x⟩ := path cold lt
  dsimp only
  rw [atFinish fn x.finish]
  obtain ⟨lo,hi,limit,room⟩ := x.interval
  exact ⟨hi,takenMono u d r _ _ fn,by omega,fun adj =>
    atFinish fn ⟨Nat.le_trans x.finish.1 (Nat.le_succ j),adj⟩,
    l,f,x.order.2.2.2.2,fn,x.receive,x.finish,rfl⟩

#assert_proof_axioms atFinish
#assert_proof_axioms headDone
#assert_proof_axioms partition
end Q1.Progress.Output.Evening.Receive
