import ECEvents

/-! The RF witness is valid because each typed reader has an earlier
writer, no intervening generation, and a concrete address. -/
namespace EveningC.Reference
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open SerialCut

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  (cold : v.state 0 = Pair.initial B) (a : ∀ d, Bytes B d)

theorem oldSpan (x : Row v d n) (t : Stage) :
    Span (schedule cold n a) ((mapping v d n).read x t) := by
  refine ⟨Ideal.written x t,rfl,?_,?_⟩
  · change lt (time cold ((mapping v d n).writer x t)) (stop cold x t)
    rw [writeTime]
    exact readAfter cold x t
  intro z typed eq
  obtain ⟨y,loc,rfl⟩ := writers (a d) x t z typed eq
  change (mapping v d n).writer y t = (mapping v d n).writer x t ∨
    lt (time cold ((mapping v d n).writer y t)) (time cold ((mapping v d n).writer x t)) ∨
    lt (stop cold x t) (time cold ((mapping v d n).writer y t))
  rw [writeTime,writeTime]
  rcases Nat.lt_trichotomy (ticket y t) (ticket x t) with older | same | later
  · exact .inr (.inl (trans (readAfter cold y t) (separated cold loc older)))
  · exact .inl (by rw [Direct.Map.writer,Direct.Map.writer,loc,same])
  · exact .inr (.inr (separated cold loc.symm later))

theorem bufferSpan (x : Row v d n) (f : F) :
    Span (schedule cold n a) ((gear v d n).pull x f) := by
  refine ⟨rfl,rfl,.inr ⟨rfl,by change (1:Nat) < 4; decide⟩,?_⟩
  intro z typed eq
  obtain ⟨y,same,rfl⟩ := fillWriters x f z typed eq
  have l := clocked cold x
  have r := clocked cold y
  have o := l.ordered
  have p := r.ordered
  rcases Nat.lt_trichotomy y.item.point.index x.item.point.index with old | id | later
  · have before := Reuse.stagingLine r l same.1.symm same.2.symm old
    exact .inr (.inl (.inl (show 2*(clock cold y).copy < 2*(clock cold x).copy by omega)))
  · rw [sameEntry same.1 same.2 id.symm]
    exact .inl rfl
  · have before := Reuse.stagingLine l r same.1 same.2 later
    exact .inr (.inr (.inl (show 2*(clock cold x).copy < 2*(clock cold y).copy by omega)))

theorem used (z : Event v n) (typed : access z = .write) :
    ∃ r, access r = .read ∧ origin r = z := by
  cases z with
  | old d e =>
    cases e with
    | put c q =>
      change Ideal.access (Ideal.Op.put (v := v) (d := d) (n := n) c q) = .write at typed
      rw [Ideal.access] at typed
      split at typed
      · rename_i present
        obtain ⟨x,t,rfl,rfl⟩ := present
        exact ⟨.old d (.get x t),rfl,rfl⟩
      · contradiction
    | get => contradiction
  | fill d x f => exact ⟨.pull d x f,rfl,rfl⟩
  | pull => contradiction
  | point => contradiction

theorem valid (n : Nat) : Valid (schedule cold n a) := by
  refine ⟨?_,used⟩
  intro r rd
  cases r with
  | old d e =>
    cases e with
    | put c q =>
      change Ideal.access (Ideal.Op.put (v := v) (d := d) (n := n) c q) = .read at rd
      rw [Ideal.access] at rd
      split at rd <;> contradiction
    | get x t => exact oldSpan cold a x t
  | pull d x f => exact bufferSpan cold a x f
  | fill => contradiction
  | point => contradiction

theorem consistentAt (n : Nat) :
    Consistent (program (schedule cold n a)) (execution (schedule cold n a)) :=
  consistent (valid cold a n)

#assert_proof_axioms oldSpan
#assert_proof_axioms bufferSpan
#assert_proof_axioms consistentAt
#print axioms consistentAt
end EveningC.Reference
