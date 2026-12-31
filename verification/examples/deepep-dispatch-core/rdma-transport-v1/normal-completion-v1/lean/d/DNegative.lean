import DNegativeTape

/-! One fixed input and one common terminal cut. Even the entire table of
consumed items, with copy ticks, cannot replace the receiver's own history.
The empty reader still publishes after each of its two skipped tickets. -/
namespace Q1.Progress.Output.DispatchNegative
open Tapes (twin left firstL lastL)
open Extra.Fifo (Cross once)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {v : Pair.Trace twin} {n p i : Nat} {e : Item}

def Timed (v : Pair.Trace twin) (n : Nat) (e : Item) (p i : Nat) :=
  ∃ x, Line v 0 0 n e x ∧ x.copy = e.clock ∧ x.publish = p ∧ x.read = i ∧ x.finish = i+1

theorem stamp (cold : v.state 0 = Pair.initial twin) (actual : Actual v 0 0 n e)
    (published : Cross (posted (v.channel e.point.channel) 0 0) p e.point.index)
    (done : Cross (taken (v.channel e.point.channel) 0 0) (i+1) e.point.index)
    (free : pending (v.channel e.point.channel) 0 0 i = none) : Timed v n e p i := by
  obtain ⟨x,h⟩ := line cold actual
  have f := once (takenMono _ _ _) h.path.finish done
  refine ⟨x,h,h.action,once (postedMono _ _ _) h.path.publish published,?_,f⟩
  have lt := h.path.order.2.2.2.2
  by_cases early : x.read < i
  · have active := (h.path.held i early (by omega)).1
    rw [free] at active
    contradiction
  · omega

theorem timing {n : Nat} (le : 32 ≤ n) :
    Timed left n firstL 17 18 ∧ Timed together n firstL 17 30 ∧
    Timed left n lastL 29 30 ∧ Timed together n lastL 29 30 := by
  obtain ⟨l₀,a₀,l₁,a₁,p₀,p₁⟩ := crossedLeft
  obtain ⟨r₀,b,r₁,q₀,q₁⟩ := crossedTogether
  exact ⟨stamp rfl (survives Tapes.actual.1 le) p₀ l₀ a₀,
    stamp rfl (survives combined.1 le) q₀ r₀ b,
    stamp rfl (survives Tapes.actual.2.2.1 le) p₁ l₁ a₁,
    stamp rfl (survives combined.2 le) q₁ r₁ b⟩

theorem noSharedLine (n m : Nat) :
    ¬ ∃ x, Line left 0 0 n firstL x ∧ Line together 0 0 m firstL x := by
  rintro ⟨x,h,k⟩
  have l : x.finish = 19 := once (takenMono _ _ _) h.path.finish crossedLeft.1
  have r : x.finish = 31 := once (takenMono _ _ _) k.path.finish crossedTogether.1
  exact (show 19 ≠ 31 by decide) (l.symm.trans r)

def changedOnly (v : Pair.Trace twin) (i : Nat) :=
  let u := v.channel 0
  if posted u 0 7 i < posted u 0 7 (i+1) then u.event 0 7 i else none

def EmptyCustomer (v : Pair.Trace twin) (n : Nat) :=
  (∀ b j, recover v 0 7 b ⟨0,j⟩ = none) ∧ (v.channel 0).Account 0 7 n ∧
    (∀ s, EmptyLine (v.channel 0) 0 7 s 0 n) ∧
    ∃ i, i < n ∧ (v.channel 0).event 0 7 i = some (.publishNvl 0) ∧
      changedOnly v i ≠ (v.channel 0).event 0 7 i

theorem emptyCustomer (cold : v.state 0 = Pair.initial twin) (finish : v.Finished n) :
    EmptyCustomer v n := by
  have empty : (twin.slice 0).rows 0 7 = 0 := by decide +kernel
  have both : ∀ s : S, 0 < (twin.slice 0).total 0 s := by decide +kernel
  have start := Native.coldChannel v cold 0
  have done := finish.complete 0
  refine ⟨zeroLookup cold empty,(v.channel 0).account start _ _ (done.retired 0 7),
    fun s => emptyLine start done empty (both s),
    cannotSuppress start done empty (both 0) (changedOnly v) ?_⟩
  intro b _ eq
  by_cases lt : posted (v.channel 0) 0 7 b < posted (v.channel 0) 0 7 (b+1)
  · exact lt
  · simp [changedOnly,lt] at eq

theorem common :
    left.Fair ∧ together.Fair ∧
      ∃ n, 32 ≤ n ∧ left.Finished n ∧ together.Finished n ∧ table left n = table together n ∧
        Timed left n firstL 17 18 ∧ Timed together n firstL 17 30 ∧
        Timed left n lastL 29 30 ∧ Timed together n lastL 29 30 ∧
        EmptyCustomer left n ∧ EmptyCustomer together n := by
  have lf : left.Fair := Native.extendFair _ _
  have rf : together.Fair := Native.extendFair _ _
  obtain ⟨a,A⟩ := Native.sustained left rfl lf
  obtain ⟨b,B⟩ := Native.sustained together rfl rf
  let n := a+b+32
  have le : 32 ≤ n := by omega
  have x := A n (by omega)
  have y := B n (by omega)
  obtain ⟨l,r,l',r'⟩ := timing le
  exact ⟨lf,rf,n,le,x,y,sameTable le,l,r,l',r',emptyCustomer rfl x,emptyCustomer rfl y⟩

theorem noDecoder :
    ¬ ∃ predict : Nat → (D → R → Point → Option Item) → Item → Nat,
      ∀ (v : Pair.Trace twin) n e x, v.state 0 = Pair.initial twin → v.Fair → v.Finished n →
        Line v 0 0 n e x → predict n (table v n) e = x.finish := by
  rintro ⟨predict,correct⟩
  obtain ⟨lf,rf,n,_,l,r,eq,⟨x,h,_,_,_,a⟩,⟨y,k,_,_,_,b⟩,_⟩ := common
  have splitRead := (correct left n firstL x rfl lf l h).trans a
  have jointRead := (correct together n firstL y rfl rf r k).trans b
  rw [eq] at splitRead
  exact (show 19 ≠ 31 by decide) (splitRead.symm.trans jointRead)

#assert_proof_axioms stamp
#assert_proof_axioms timing
#assert_proof_axioms noSharedLine
#assert_proof_axioms emptyCustomer
#assert_proof_axioms common
#assert_proof_axioms noDecoder
#print axioms stamp
#print axioms timing
#print axioms noSharedLine
#print axioms emptyCustomer
#print axioms common
#print axioms noDecoder
end Q1.Progress.Output.DispatchNegative
