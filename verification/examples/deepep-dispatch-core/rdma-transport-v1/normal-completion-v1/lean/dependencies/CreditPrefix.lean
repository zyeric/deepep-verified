import AHStableCut

/-! Public entry point for finite replays. At a real B tick,
either a wrapped installation is added at the old length, or each
previous receipt remains fixed. Both cases allow an empty F2 segment
elsewhere, without allowing any receipt to move to a new history. -/
namespace Q1.Progress.CreditBridge.Lift
open NativeVote (Receipt Index Audit)
variable {l : Launch} {c d : D} {s : S} {x y : World} {o : Attempt}
  {p q : List Attempt} {i j n : Nat} {h : Index} {u : Run (l.slice c)}

theorem shorter {a : Input} {v : Run a} (long : Continues v q) (le : p <+: q) :
    Continues v p := by
  have keep := congrArg (List.take p.length) long.2
  rw [Tape,←List.map_take,List.take_range,Nat.min_eq_left le.length_le] at keep
  exact ⟨long.1,keep.trans (List.prefix_iff_eq_take.mp le).symm⟩

theorem Stable.restrict (long : Stable l c d s q i j h) (le : p <+: q) (lt : i < p.length) :
    Stable l c d s p i j h := by
  have v : Continues (follow (l.slice c) q) q := ⟨rfl,preserved _ _⟩
  exact stable (shorter v le) lt (long.resident _ v).1

structure Certified (l : Launch) (c : D) (p : List Attempt) (x : World) : Prop
    extends Checked (l.slice c) c p x where
  audit : ∀ u : Run (l.slice c), Continues u p → Audit u c p.length
  recorded : ∀ d s j, 4 ≤ j → (covered x d s j ↔ ∃ i h, Stable l c d s p i j h)

theorem certify (claim : Slice l c p x) : Certified l c p x :=
  ⟨claim,fun _ ran => NativeVote.audit _ ran.1 _ _,fun _ _ _ => fixedOfSlice claim⟩

theorem Certified.initial (l : Launch) (c : D) :
    Certified l c [] (World.initial (l.slice c)) := certify (consume _ rfl)

theorem Certified.step (claim : Certified l c p x) (fire : World.tick (l.slice c) o x = some y) :
    Certified l c (p ++ [o]) y := certify (claim.toChecked.step fire)

theorem Certified.edge (claim : Certified l c p x) (fire : World.tick (l.slice c) o x = some y)
    (d : D) (s : S) (j : Nat) (wrap : 4 ≤ j) :
    (∀ i h, Stable l c d s p i j h ↔ i < p.length ∧ Stable l c d s (p ++ [o]) i j h) ∧
    ((¬covered x d s j ∧ covered y d s j) ↔
      ∃ h, Stable l c d s (p ++ [o]) p.length j h) := by
  have part : p <+: p ++ [o] := ⟨[o],rfl⟩
  have next := claim.step fire
  refine ⟨fun _ _ => ⟨fun a => ⟨a.inside,a.weaken part⟩,fun a => a.2.restrict part a.1⟩,?_,?_⟩
  · rintro ⟨before,after⟩
    obtain ⟨k,h,receipt⟩ := (next.recorded d s j wrap).mp after
    have bound := receipt.inside
    rw [List.length_append,List.length_singleton] at bound
    have first : ¬ k < p.length := fun lt => before
      ((claim.recorded d s j wrap).mpr ⟨k,h,receipt.restrict part lt⟩)
    have eq : k = p.length := by omega
    exact ⟨h,eq ▸ receipt⟩
  rintro ⟨h,receipt⟩
  refine ⟨?_,(next.recorded d s j wrap).mpr ⟨_,_,receipt⟩⟩
  intro yes
  obtain ⟨k,g,past⟩ := (claim.recorded d s j wrap).mp yes
  exact Nat.ne_of_lt past.inside ((past.weaken part).only receipt).1

theorem Certified.onTrace (v : Pair.Trace l) (cold : v.state 0 = Pair.initial l) (c : D) (n : Nat) :
    Certified l c (Tape (v.channel c) n) (v.state n c) :=
  certify (consume _ (safe (v.channel c) (congrFun cold c) n).replay)

theorem fixedOnTrace (v : Pair.Trace l) (cold : v.state 0 = Pair.initial l)
    (wrap : 4 ≤ j) : covered (v.state n c) d s j ↔
      ∃ i h, Stable l c d s (Tape (v.channel c) n) i j h :=
  (Certified.onTrace v cold c n).recorded d s j wrap

theorem prefixAndFinish (v : Pair.Trace l) (cold : v.state 0 = Pair.initial l) (fair : v.Fair) :
    (∀ c i, Certified l c (Tape (v.channel c) i) (v.state i c)) ∧
    ∃ n, v.Finished n ∧ ∀ c d s j, j < (l.slice c).total d s → 4 ≤ j →
      ∃ i h, Stable l c d s (Tape (v.channel c) (i+1)) i j h ∧
        NativeVote.CompleteReceipt (v.channel c) c d s n i j h ∧
        (∀ m, i < m → Stable l c d s (Tape (v.channel c) m) i j h) ∧
        (Reads (v.channel c) d n ↔ ∃ t f, Completed (v.channel c) c d n t f ∧
          NativeVote.Recognized (v.channel c) c d s i j h f) := by
  obtain ⟨_,n,done,after⟩ := NativeVote.paired v cold fair
  refine ⟨Certified.onTrace v cold,n,done,?_⟩
  intro c d s j hi lo
  obtain ⟨i,h,paid,iffAt⟩ := after n (Nat.le_refl _) c d s j hi lo
  have kept (m : Nat) (lt : i < m) : Stable l c d s (Tape (v.channel c) m) i j h := by
    have len : (Tape (v.channel c) m).length = m := by simp [Tape]
    exact stable ⟨congrFun cold c,by rw [len]⟩ (by rwa [len]) paid.paid
  exact ⟨i,h,kept _ (Nat.lt_succ_self _),paid,kept,iffAt⟩

#assert_proof_axioms Certified.initial
#assert_proof_axioms Certified.step
#assert_proof_axioms Certified.edge
#assert_proof_axioms fixedOnTrace
#assert_proof_axioms prefixAndFinish
#print axioms prefixAndFinish
end Q1.Progress.CreditBridge.Lift
