import BBacking

/-! The same attempt at the same reachable point can instead take a
fresh value. Both alternatives pass the control window and complete. -/
namespace Q1.Progress.Native.Trial
variable {c : D} {s : S} {v : Pair.Trace launch} {i : Nat}

def chooseFresh (c : D) (s : S) := Choice.mk c (fresh (.start s 4))

structure Alternative (c : D) (s : S) (v w : Pair.Trace launch) (i : Nat) : Prop where
  matchTape : tape w.offer (i+1) = tape v.offer (i+1)
  sameWorld : ∀ j, j ≤ i+1 → w.state j = v.state j
  selected : w.offer (i+1) = chooseFresh c s
  other : ∀ j, j ≠ i+1 → w.offer j = v.offer j
  alternate : Packed (w.state (i+1) c) (w.state (i+2) c) s 4
  reads : ((w.state (i+2) c).tx s).cache 0 (Input.warp 4) = (v.state (i+1) c).heads s 0
  changed : ((v.state (i+2) c).tx s).cache 0 (Input.warp 4) <
      ((w.state (i+2) c).tx s).cache 0 (Input.warp 4)
  backed : ∀ e n, Backed (w.channel e) n
  fair : w.Fair
  safe : Solution Checked w

theorem Defect.alternative (h : Defect c s v i) : ∃ w, Alternative c s v w i := by
  let p := tape v.offer (i+1) ++ [chooseFresh c s]
  let w := extend launch p
  have len : p.length = i+2 := by simp [p]
  have keep : tape w.offer p.length = p := kept _ _
  rw [len,tape_succ] at keep
  have eq := List.append_inj keep (by simp)
  have old := agrees (v := w) (w := v) rfl h.cold eq.1
  have selected : w.offer (i+1) = chooseFresh c s := List.singleton_inj.mp eq.2
  have rest (j) (ne : j ≠ i+1) : w.offer j = v.offer j := by
    by_cases short : j < i+1
    · have sub := (old (j+1) short).1
      rw [tape_succ,tape_succ] at sub
      exact List.singleton_inj.mp (List.append_inj_right' sub rfl)
    · rw [h.ordinary j ne]
      exact past p (Pair.choose launch) (by omega)
  have backed (e : D) (n) : Backed (w.channel e) n := by
    apply backedFresh
    intro j _ l
    change ((w.offer j).atChannel e).sample l = none
    by_cases ind : j = i+1
    · rw [ind,selected]
      unfold Choice.atChannel; split <;> rfl
    · rw [rest _ ind,h.ordinary _ ind]
      unfold Choice.atChannel; split <;> rfl
  have now : w.state (i+1) = v.state (i+1) := (old _ (Nat.le_refl _)).2
  have site : (w.channel c).offer (i+1) = fresh (.start s 4) := by
    change (w.offer (i+1)).atChannel c = _
    rw [selected]
    simp [chooseFresh,Choice.atChannel]
  have read : Samples (launch.slice c) (w.state (i+1) c) ((w.channel c).offer (i+1)) 0 s 4 := by
    rw [now,site]
    exact ⟨rfl,h.asks.route,h.asks.openToken,h.asks.prior,h.asks.blocked⟩
  have f := frame ((w.channel c).reached (i+1)) ((w.channel c).step (i+1))
  have cache : ((w.state (i+2) c).tx s).cache 0 (Input.warp 4) = (v.state (i+1) c).heads s 0 := by
    have real := read.cache f
    rw [read.value,site,now] at real
    exact real.trans (Nat.min_self _)
  have high : 2 ≤ (v.state (i+1) c).heads s 0 := h.firstPayment.threshold
  have lower : ((v.state (i+2) c).tx s).cache 0 (Input.warp 4) = 1 :=
    (h.persistent _ (Nat.le_refl _)).1
  refine ⟨w,eq.1,fun _ l => (old _ l).2,selected,rest,(reserved read f).mpr ?_,cache,by omega,
    backed,extendFair _ _,verified w rfl (extendFair _ _)⟩
  intro d hit
  rw [unique c s d hit,(hits c s).2.1]
  change 4 < ((w.state (i+2) c).tx s).cache 0 (Input.warp 4) + 4
  omega

#assert_proof_axioms Defect.alternative
end Q1.Progress.Native.Trial
