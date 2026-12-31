import BFirst

/-! The smallest positive impossible observation for chunk two. A single
permitted stale read suffices; all other offered samples can be fresh.
The comparison is only the indicated column and warp cache. -/
namespace Q1.Progress.Native.Trial
variable {c : D} {s : S} {i n : Nat} {v : Pair.Trace launch}

theorem fixedCache (u : Run (launch.slice c)) (packed : ((u.state n).tx s).packed 4 = true)
    (bad : ((u.state n).tx s).cache 0 (Input.warp 4) = 1) (j : Nat) (later : n ≤ j) :
    ((u.state j).tx s).packed 4 = true ∧ ((u.state j).tx s).cache 0 (Input.warp 4) = 1 := by
  induction later with
  | refl => exact ⟨packed,bad⟩
  | @step k _ ih =>
    have f := frame (u.reached k) (u.step k)
    refine ⟨(f.move.jobs s).packed _ ih.1,?_⟩
    by_cases same : ((u.state (k+1)).tx s).cache 0 (Input.warp 4) =
        ((u.state k).tx s).cache 0 (Input.warp 4)
    · exact same.trans ih.2
    obtain ⟨t,warp,read,_⟩ := f.cacheChanged same
    have small := (((launch.slice c).mem _ _ _).mp read.route).1
    rw [(size c s).1] at small
    have w : 4 = t % 7 := congrArg Fin.val warp
    have eq : t = 4 := by omega
    subst t
    exact (Bool.false_ne_true (read.openToken.symm.trans ih.1)).elim

structure Defect (c : D) (s : S) (v : Pair.Trace launch) (i : Nat) : Prop where
  cold : v.state 0 = Pair.initial launch
  fair : v.Fair
  safety : Solution Native.Ports v
  firstPayment : First c s (v.channel c) i
  old : ∀ j, j ≤ i+1 → Exact c s (v.state j c)
  ordinary : ∀ j, j ≠ i+1 → v.offer j = Pair.choose launch j
  chosen : v.offer (i+1) = ⟨c,ask s 1⟩
  asks : Samples (launch.slice c) (v.state (i+1) c) ((v.channel c).offer (i+1)) 0 s 4
  sample : creditRead (launch.slice c) (v.state (i+1) c) ((v.channel c).offer (i+1)) s 0 = 1
  reuse : Packed (v.state (i+1) c) (v.state (i+2) c) s 4
  noAmount : ∀ h, Extra.Fifo.applied (v.channel c) 0 s h ≠ 1 ∧ Extra.Fifo.issued (v.channel c) 0 s h ≠ 1
  persistent : ∀ j, i+2 ≤ j → ((v.state j c).tx s).cache 0 (Input.warp 4) = 1 ∧ ¬ Exact c s (v.state j c)
  alone : ∀ e, e ≠ c → v.state (i+2) e = v.state (i+1) e

theorem splice (w : Pair.Trace launch) (cold : w.state 0 = Pair.initial launch)
    (reg : ∀ j, w.offer j = Pair.choose launch j)
    (priorStep : First c s (w.channel c) i) :
    ∃ v : Pair.Trace launch, v.state 0 = Pair.initial launch ∧ v.Fair ∧
      First c s (v.channel c) i ∧ (∀ j, j ≠ i+1 → v.offer j = Pair.choose launch j) ∧
      v.offer (i+1) = ⟨c,ask s 1⟩ := by
  let p := tape w.offer (i+1) ++ [Choice.mk c (ask s 1)]
  let u := extend launch p
  have len : p.length = i+2 := by simp [p]
  have keep : tape u.offer p.length = p := kept _ _
  rw [len,tape_succ] at keep
  have eq := List.append_inj keep (by simp)
  have above (j) (le : j ≤ i+1) : (u.channel c).state j = (w.channel c).state j :=
    congrFun (agrees (v := u) (w := w) rfl cold eq.1 j le).2 c
  have a := above i (by omega)
  have b := above (i+1) (by omega)
  have equal : (u.channel c).offer i = (w.channel c).offer i := by
    have t := eq.1
    rw [tape_succ,tape_succ] at t
    exact congrArg (fun k : Choice => k.atChannel c)
      (List.singleton_inj.mp (List.append_inj_right' t rfl))
  have ordinary (j) (ne : j ≠ i+1) : u.offer j = Pair.choose launch j := by
    by_cases prev : j < i+1
    · have short := (agrees (v := u) (w := w) rfl cold eq.1 (j+1) prev).1
      rw [tape_succ,tape_succ] at short
      exact (List.singleton_inj.mp (List.append_inj_right' short rfl)).trans (reg j)
    · exact past p (Pair.choose launch) (by omega)
  refine ⟨u,rfl,extendFair _ _,?_,ordinary,List.singleton_inj.mp eq.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j le
    rw [above j (by omega)]
    exact priorStep.small j le
  · rw [Run.site,equal]
    exact priorStep.act
  · rw [b]
    exact priorStep.threshold
  · rw [a,b]
    exact priorStep.unchanged

theorem refute (c : D) (s : S) : ∃ v i, Defect c s v i := by
  let w := extend launch []
  obtain ⟨i,h⟩ := first (w.channel c) rfl (extendFair launch [] c) s
  obtain ⟨u,cold,fair,step,ordinary,offer⟩ := splice w rfl (fun _ => rfl) h
  have selected : (u.channel c).offer (i+1) = ask s 1 := by
    change (u.offer (i+1)).atChannel c = _
    rw [offer]
    simp [Choice.atChannel]
  have prev := step.small i (Nat.le_refl _)
  have zero : (((u.channel c).state (i+1)).tx s).cache 0 (Input.warp 4) = 0 := by
    rw [step.unchanged]; exact prev.cache _
  have openToken : (((u.channel c).state (i+1)).tx s).packed 4 = false := by
    rw [step.unchanged]; exact prev.openToken
  have edge := (u.channel c).step (i+1)
  rw [selected] at edge
  obtain ⟨asked,sample,one,reuse⟩ :=
    admitAt ((u.channel c).reached (i+1)) zero openToken step.threshold edge
  refine ⟨u,i,cold,fair,Native.control u cold fair,step,?_,ordinary,offer,?_,?_,reuse,
      neverOne (u.channel c) (coldChannel u cold c) 0 s,?_,?_⟩
  · intro j le
    by_cases last : j = i+1
    · subst j; exact exactZero zero
    · exact exactZero ((step.small j (by omega)).cache _)
  · rw [selected]; exact asked
  · rw [selected]; exact sample
  · intro j le
    have eq := (fixedCache (u.channel c) reuse.2 one j le).2
    exact ⟨eq,notOne eq⟩
  · intro e ne
    apply Pair.isolated (u.step (i+1))
    rw [offer]
    exact Ne.symm ne

theorem untilFinished (h : Defect c s v i) :
    Eventually (fun n => v.Finished n ∧ At Native.Ports v n ∧ ¬ Exact c s (v.state n c)) := by
  obtain ⟨m,done⟩ := h.safety.finish
  refine ⟨max (i+2) m,fun n le => ?_⟩
  exact ⟨(done n (by omega)).1,(done n (by omega)).2,(h.persistent n (by omega)).2⟩

#assert_proof_axioms fixedCache
#assert_proof_axioms splice
#assert_proof_axioms refute
#assert_proof_axioms untilFinished
end Q1.Progress.Native.Trial
