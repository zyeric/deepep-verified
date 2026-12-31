import W2CutPrefix

/-! At completed cuts even the effective tape, grants, empty batches and
cache samples coincide. The raw Choice stream is deliberately unfiltered. -/
namespace Q1.Progress.Output.Dispatch.W2Cut
open CommVerify.DeepEP.Normal
open Q1.Progress.Output.Evening
set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {a : Q1.Progress.Input} {u : Run a} {n m : Nat}

private theorem stable {α : Type} (f : Nat → α)
    (step : ∀ k, Complete a (u.cut k) → f (k+1) = f k)
    (x : Complete a (u.cut n)) (y : Complete a (u.cut m)) : f n = f m := by
  have tail {i j : Nat} (h : Complete a (u.cut i)) (le : i ≤ j) : f j = f i := by
    induction le with
    | refl => rfl
    | @step k ge ih =>
      have now : Complete a (u.cut k) := by rw [Run.cut,u.stays h k ge]; exact h
      exact (step k now).trans ih
  rcases Nat.le_total n m with le|le
  · exact (tail x le).symm
  · exact tail y le

theorem noBatch (h : Complete a (u.cut n)) (d : D) (r : R) :
    Walk.batchAt u d r n = none := by
  cases recorded : Walk.batchAt u d r n with
  | none => rfl
  | some b =>
    have store := (Walk.stepAt recorded).1
    obtain ⟨lt,bound,_⟩ := u.storeProperties _ _ store
    have eq : ((u.cut n).port d r).report b.s = a.total d b.s := h.reports d r b.s
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans bound (Nat.le_of_eq eq.symm)) lt)

theorem batches (x : Complete a (u.cut n)) (y : Complete a (u.cut m)) (d : D) (r : R) :
    Walk.batches u d r n = Walk.batches u d r m := by
  refine stable (Walk.batches u d r) ?_ x y
  intro k h
  rw [Walk.append,noBatch h,Option.toList_none,List.append_nil]

theorem samples (x : Complete a (u.cut n)) (y : Complete a (u.cut m)) (d : D) (r : R) :
    Reserve.rows u d r n = Reserve.rows u d r m := by
  refine stable (Reserve.rows u d r) ?_ x y
  intro k h
  unfold Reserve.rows
  rw [Walk.addOne _ k,noBatch h,Option.map_none,Option.toList_none,List.append_nil]

theorem tapes (x : Complete a (u.cut n)) (y : Complete a (u.cut m)) (d : D) (s : S) :
    Sender.tape u d s n = Sender.tape u d s m := by
  refine stable (Sender.tape u d s) ?_ x y
  intro k h
  have ended : (CreditBridge.board u d k).exited = true := h.exited d
  have stopped : Sender.votes u d s k = [] := by
    rw [Sender.votes]
    split
    · simp [Sender.polls,CreditBridge.Lift.scanTags,ended]
    · rfl
  have steady (r : R) : Extra.Fifo.report u d s r (k+1) = Extra.Fifo.report u d s r k :=
    congrArg (fun z : World => ((z.cut a).port d r).report s) (u.stays h _ (Nat.le_succ k))
  have gone (r : R) : Sender.retired u d r k = true := h.retired d r
  have nothing : Sender.rows u d s k = [] := by
    simp [Sender.rows,Sender.block,Sender.leave,steady,gone]
  rw [Sender.tapeStep,stopped,nothing,List.nil_append,List.append_nil]

theorem charges (x : Complete a (u.cut n)) (y : Complete a (u.cut m)) (d : D) (s : S) :
    Sender.charges u d s n = Sender.charges u d s m := by
  refine stable (Sender.charges u d s) ?_ x y
  intro k h
  have eq : CreditBridge.board u d (k+1) = CreditBridge.board u d k :=
    congrArg (fun z : World => z.scan d) (u.stays h _ (Nat.le_succ k))
  rw [Sender.chargeStep,eq,Sender.addition,ite_eq_right (Nat.lt_irrefl _),List.append_nil]

private theorem futureZero (d : D) (r : R) {j : Nat} (high : taken u d r n ≤ j) :
    Receive.stop u d r n j = 0 := by
  have absent : ¬ ∃ k, k < n ∧ Extra.Fifo.Cross (taken u d r) k j := by
    rintro ⟨k,lt,cross⟩
    exact Nat.not_lt_of_ge (Nat.le_trans (takenMono u d r (k+1) n lt) high) cross.2
  rw [Receive.stop,dite_eq_right absent]

theorem stops (cold : u.state 0 = World.initial a)
    (x : Complete a (u.cut n)) (y : Complete a (u.cut m)) (d : D) (r : R) :
    Receive.stop u d r n = Receive.stop u d r m := by
  have eq : taken u d r n = taken u d r m :=
    (x.windows d r).2.1.trans (y.windows d r).2.1.symm
  funext j
  by_cases lt : j < taken u d r n
  · rcases Nat.le_total n m with le|le
    · exact keepStop cold le lt
    · exact (keepStop cold le (Nat.lt_of_lt_of_eq lt eq)).symm
  exact (futureZero d r (Nat.le_of_not_lt lt)).trans
    (futureZero d r (Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.le_of_not_lt lt))).symm

variable {B : Launch} {v : Pair.Trace B}

theorem grants (x : v.Finished n) (y : v.Finished m) (c d : D) (s : S) :
    Port.grants v c d s n = Port.grants v c d s m :=
  charges (x.complete c) (y.complete c) d s

theorem walks (cold : v.state 0 = Pair.initial B) (x : v.Finished n) (y : v.Finished m)
    (c d : D) :
    Build.walk v n c d = Build.walk v m c d := by
  funext r
  have bs := batches (x.complete c) (y.complete c) d r
  have rs := samples (x.complete c) (y.complete c) d r
  have ends := stops (congrFun cold c) (x.complete c) (y.complete c) d r
  have queues : Build.queue v n c d r = Build.queue v m c d r := by
    unfold Build.queue
    rw [bs,ends]
  have records : Build.record v n c d r = Build.record v m c d r := by
    unfold Build.record
    rw [queues]
  unfold Build.walk
  rw [bs,rs,records]

#assert_proof_axioms batches
#assert_proof_axioms samples
#assert_proof_axioms tapes
#assert_proof_axioms charges
#assert_proof_axioms stops
#assert_proof_axioms grants
#assert_proof_axioms walks
#print axioms walks
end Q1.Progress.Output.Dispatch.W2Cut
