import VSingle
import VCut

/-! Insert B.localPath after a cut-preserving repair. A ready guard
at the original cut is still enabled at this point. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u v z f : Run a} {m : Mode} {d c : D} {n i j b : Nat}

theorem alignedStage (init : u.state 0 = World.initial a) (h : Viable m u d n) :
    FixedBlock m (witness m u d n) d n (repair m (u.state n) d).length := by
  let w := witness m u d n
  let p := repair m (u.state n) d
  obtain ⟨eq,atN⟩ := retainedAt (n := n) u.offer w.offer p (Native.roundChoice a) rfl
  have same : Same u w n := ⟨init,eq⟩
  have endState := same.state (Nat.le_refl _)
  have ready : Prepared m (w.state n) d := endState ▸ h.2
  have changeTape : p = repair m (w.state n) d := congrArg (fun x => repair m x d) endState
  change FixedBlock m w d n p.length
  rw [changeTape] at atN ⊢
  exact repairWorks (stopped (u := w) rfl d n) ready atN

theorem replayTail (start : v.state j = f.state 0) (hit : At v.offer j (Native.tape f.offer b)) :
    ∀ k, k ≤ b → v.state (j+k) = f.state k := by
  intro k le
  induction k with
  | zero => exact start
  | succ k ih =>
    have e : v.offer (j+k) = f.offer k := by
      simpa [Native.tape] using hit k (by simp; omega)
    rw [←Nat.add_assoc,v.next,f.next]
    unfold Run.site Run.values
    rw [ih (by omega),e]

theorem chooseAfter (init : z.state 0 = World.initial a) (j : Nat) (k : Work)
    (enabled : Ready a (z.cut j) k) :
    ∃ v : Run a, Same z v j ∧ FreshAfter v j ∧ v.Fair ∧
      ∃ b, 0 < b ∧
      (∀ i, i < b → k.uses (v.site (j+i)) = true ∧ v.cut (j+i) = z.cut j) ∧
      Grows (z.cut j) (v.cut (j+b)) ∧ v.cut (j+b) ≠ z.cut j ∧
      CommVerify.replay (World.tick a) (Native.tape (fun i => v.offer (j+i)) b) (z.state j)
        = some (v.state (j+b)) := by
  let f := focused (z.reached j) k
  obtain ⟨b,pos,earlier,grows,diff,path⟩ := localPath (z.reached j) k enabled
  let p := Native.tape f.offer b
  let v := Native.single a (Native.tape z.offer j ++ p)
  obtain ⟨equal,attempts⟩ := retainedAt (n := j) z.offer v.offer p (Native.roundChoice a) rfl
  have same : Same z v j := ⟨init,equal⟩
  have atJ : v.state j = f.state 0 := (same.state (Nat.le_refl _)).symm
  have agree := replayTail atJ (b := b) attempts
  have offers : ∀ i, i < b → v.offer (j+i) = f.offer i := by
    intro i hi
    simpa [p,Native.tape] using attempts i (by simp [p,hi])
  have atB := agree b (Nat.le_refl _)
  have endCut : v.cut (j+b) = f.cut b := congrArg (fun x : World => x.cut a) atB
  refine ⟨v,same,?_,Native.singleFair _ _,b,pos,?_,endCut.symm ▸ grows,?_,?_⟩
  · intro i hi
    by_cases lo : i < j+b
    · apply nowAt (k := focus a k (i-j))
      have eq := offers (i-j) (by omega)
      rw [Nat.add_sub_of_le hi] at eq
      exact eq
    · apply nowAt (k := (Native.roundChoice a i).site)
      exact Native.past (Native.tape z.offer j ++ p) (Native.roundChoice a) (by simp [p]; omega)
  · intro i hi
    unfold Run.site Run.cut
    rw [offers i hi,agree i (Nat.le_of_lt hi)]
    exact earlier i hi
  · rw [endCut]
    exact diff
  · have copied : Native.tape (fun i => v.offer (j+i)) b = p := by
      apply List.map_congr_left
      exact fun i hi => offers i (List.mem_range.mp hi)
    rw [copied,atB]
    exact path

structure Priority (u v : Run a) (n : Nat) (k : Work) (j b : Nat) : Prop where
  delay : n ≤ j ∧ j ≤ n+15
  positive : 0 < b
  before : ∀ i, n ≤ i → i ≤ j → v.cut i = u.cut n
  uses : ∀ i, i < b → k.uses (v.site (j+i)) = true ∧ v.cut (j+i) = u.cut n
  grows : Grows (u.cut n) (v.cut (j+b))
  strict : v.cut (j+b) ≠ u.cut n
  replay : CommVerify.replay (World.tick a) (Native.tape (fun i => v.offer (j+i)) b) (v.state j)
    = some (v.state (j+b))

theorem prioritize (init : u.state 0 = World.initial a) (h : Viable m u d n)
    (k : Work) (ready : Ready a (u.cut n) k) :
    ∃ v : Run a, Success m u v d n ∧ ∃ j b, Priority u v n k j b := by
  let z := witness m u d n
  let j := n + (repair m (u.state n) d).length
  have block := alignedStage init h
  have same := (construct init h).1.same
  have cut : z.cut n = u.cut n := congrArg (fun x : World => x.cut a) (same.state (Nat.le_refl _)).symm
  have lo : n ≤ j := Nat.le_add_right _ _
  have atJ : z.cut j = u.cut n := (block.flat lo (Nat.le_refl _)).trans cut
  obtain ⟨v,later,latest,fair,b,pos,early,grow,ne,ran⟩ :=
    chooseAfter (z := z) rfl j k (atJ.symm ▸ ready)
  have vst : v.state 0 = World.initial a := later.1.symm
  have keep : Same u v n := ⟨init.trans vst.symm,fun i hi =>
    (same.2 i hi).trans (later.2 i (by omega))⟩
  have part : FixedBlock m v d n (repair m (u.state n) d).length := by
    have eq : repair m (u.state n) d = repair m (v.state n) d :=
      congrArg (fun x => repair m x d) (keep.state (Nat.le_refl _))
    have ok : Prepared m (v.state n) d := (keep.state (Nat.le_refl _)) ▸ h.2
    have step : At v.offer n (repair m (u.state n) d) := by
      obtain ⟨_,calls⟩ := retainedAt (n := n) u.offer z.offer (repair m (u.state n) d)
        (Native.roundChoice a) rfl
      intro i hi
      rw [←later.2 (n+i) (by unfold j; omega)]
      exact calls i hi
    rw [eq] at step ⊢
    exact repairWorks (stopped vst d n) ok step
  have pol := policyAfter (m := m) vst (fun i l r => (part.moves i l r).2.2.1) latest
  have reads := splice (m := m) vst (keep.reads init h.1) lo
    (fun i l r => ⟨(part.moves i l r).2.1,(part.moves i l r).2.2.1⟩) part.result latest
  refine ⟨v,⟨keep,pol,fair,?_,fun c =>
    ⟨(streamIff _ vst c d).mpr reads,anchored keep reads⟩⟩,j,b,⟨lo,Nat.add_le_add_left (short _ _ _) n⟩,
    pos,?_,?_,?_,?_,?_⟩
  · obtain ⟨r,done⟩ := fair.terminates
    exact ⟨max r (n+1),fun t ht => ⟨by omega,done t (by omega),safe _ vst t⟩⟩
  · intro i l r
    have e : v.cut i = z.cut i := congrArg (fun x : World => x.cut a) (later.state r).symm
    exact e.trans ((block.flat l r).trans cut)
  · intro i hi
    exact ⟨(early i hi).1,((early i hi).2).trans atJ⟩
  · rw [←atJ]; exact grow
  · rw [←atJ]; exact ne
  · rw [←later.state (Nat.le_refl j)]; exact ran

#assert_proof_axioms chooseAfter
#assert_proof_axioms prioritize
end Q1.Progress.Viability
