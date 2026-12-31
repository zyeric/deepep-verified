import ECRefMemory

/-! Nonempty same-history client. The stronger program serializes the
logical operations of both domains along one refined clock. Release and
acquire are unnecessary *in this reference only*. -/
namespace EveningC.Reference
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Use)
open CommVerify.EventGraph
open SerialCut

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
  {cold : v.state 0 = Pair.initial B} {a : ∀ d, Bytes B d}
  {X : Execution (Event v n) Nat}

theorem link {x y : Event v n} (h : lt (time cold x) (time cold y)) :
    Link (program (schedule cold n a)) X x y := .localOrder h

theorem peerTime (cold : v.state 0 = Pair.initial B) (x : Row v d n) (f : F) :
    time cold (peer (mapping v d n) x f) = (2*(clock cold x).copy,5) := by
  have h (u : Use) : time cold (peer (mapping v d n) x u.field) =
      (2*(clock cold x).copy,5) := writeTime cold x (.slot u)
  cases f with
  | x w => exact h (.x w)
  | domain => exact h (.domain 0)
  | mask => exact h (.mask 0)
  | idx k => exact h (.idx k)
  | weight k => exact h (.weight k)

theorem readTime (cold : v.state 0 = Pair.initial B) (x : Row v d n) (t : Stage) :
    time cold ((mapping v d n).read x t) = stop cold x t := rfl

theorem ofLine {x : Row v d n} {i : Clocks} (h : At x i) : clock cold x = i :=
  (clocked cold x).unique h

theorem flight (ok : Consistent (program (schedule cold n a)) X) (d : D) :
    Capture (program (schedule cold n a)) X (mapping v d n) (gear v d n) := by
  refine ⟨cold,ok,buffer cold a n d X,fun x => ⟨rfl,rfl,rfl,rfl⟩,
    fun x f => ⟨rfl,rfl⟩,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x f
    rw [ordinary ok]
    rfl
  · intro x f
    exact link (.inr ⟨rfl,show 0 < 1 by decide⟩)
  · intro x f
    exact link (.inr ⟨rfl,show 1 < 2 by decide⟩)
  · intro x
    exact link (.inr ⟨rfl,show 2 < 3 by decide⟩)
  · intro x f
    exact link (.inr ⟨rfl,show 3 < 4 by decide⟩)
  · intro x f _
    have o := (clocked cold x).ordered
    exact link (.inl (show 2*(clock cold x).copy < 2*(clock cold x).wait by omega))
  · intro x y i j l r _ before f
    rw [← ofLine (cold := cold) l,← ofLine (cold := cold) r] at before
    exact link (.inl (show 2*(clock cold x).wait < 2*(clock cold y).copy by omega))

theorem handoffs (cold : v.state 0 = Pair.initial B) (a : ∀ d, Bytes B d)
    (X : Execution (Event v n) Nat) (d : D) :
    Handoffs (program (schedule cold n a)) X (mapping v d n) (gear v d n) := by
  constructor
  · intro x i l f
    apply link
    rw [writeTime,readTime]
    exact readAfter cold x _
  · intro x y i j l r _ _ _ before f
    apply link
    rw [writeTime]
    rw [← ofLine (cold := cold) l,← ofLine (cold := cold) r] at before
    have o := (clocked cold y).ordered
    exact .inl (show 2*(clock cold x).wait < 2*(clock cold y).land by omega)
  · intro x f
    apply link
    rw [peerTime]
    exact .inr ⟨rfl,show 4 < 5 by decide⟩
  · intro x _ _
    have o := (clocked cold x).ordered
    refine .full rfl ?_ ?_ ?_
    · intro f
      apply link
      rw [peerTime]
      exact .inl (show 2*(clock cold x).copy < 2*(clock cold x).wait by omega)
    · exact link (.inl (show 2*(clock cold x).wait < 2*(clock cold x).publish by omega))
    · exact link (.inl (show 2*(clock cold x).publish < 2*(clock cold x).read by omega))
  · intro x u
    have o := (clocked cold x).ordered
    exact link (.inl (show 2*(clock cold x).read < 2*(clock cold x).finish by omega))
  · intro x u
    exact link (.inl (Nat.lt_succ_self (2*(clock cold x).finish)))
  · intro x y i j l r _ _ before f
    rw [← ofLine (cold := cold) l,← ofLine (cold := cold) r] at before
    apply link
    rw [peerTime]
    exact .inl (show 2*(clock cold x).finish+1 < 2*(clock cold y).copy by omega)
  · intro x b
    apply link
    rw [readTime,writeTime]
    exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  · intro x b
    apply link
    rw [writeTime,readTime]
    exact readAfter cold x _
  · intro x y same old b
    apply link
    rw [readTime,writeTime]
    exact separated cold (t := .tile b) (by simp [cell,same.1,same.2]) old
  · intro x f
    apply link
    rw [writeTime,readTime]
    exact readAfter cold x _
  · intro x b
    apply link
    rw [readTime,writeTime]
    exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  · intro x f u _
    apply link
    rw [readTime,writeTime]
    exact .inr ⟨rfl,show 5*x.item.point.index < 5*x.item.point.index+3 by omega⟩

theorem every (ok : Consistent (program (schedule cold n a)) X) (d : D) :
    Provider v n (a d) (program (schedule cold n a)) X (mapping v d n) (gear v d n) :=
  ⟨flight ok d,cells ok d,handoffs cold a X d,semantic ok d⟩

theorem realize (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) :
    ∃ (E A : Type) (P : Program E A Nat) (X : Execution E Nat)
      (m : ∀ d, Direct.Map v d n E A) (w : ∀ d, Gear v d n E A),
      ∀ d, Provider v n (a d) P X (m d) (w d) :=
  ⟨Event v n,Addr,program (schedule cold n a),execution (schedule cold n a),
    fun d => mapping v d n,fun d => gear v d n,every (consistentAt cold a n)⟩

#assert_proof_axioms flight
#assert_proof_axioms handoffs
#assert_proof_axioms every
#assert_proof_axioms realize
#print axioms every
#print axioms realize
end EveningC.Reference
