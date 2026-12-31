import BVisibleFrames

/-! Shared counting lemma over native steps. Count all four frame
lists with multiplicity. A local join can account for at most one
unrepresented native change per channel/source pair. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
open Potential (Tracks total changes weight useful)
variable {B : Launch} {v : Pair.Trace B} {l : Lines v} {i j t n : Nat}

def volume (l : Lines v) (i : Nat) :=
  total (fun c => total (fun d => size l c d i))

def joins (v : Pair.Trace B) (i : Nat) :=
  total (fun c => total (fun s => Potential.bit (((v.channel c).cut i).joined s)))

theorem growFrames (l : Lines v) (le : i ≤ j) :
    Tracks (volume l i) (volume l j) (∀ c d, size l c d i = size l c d j) :=
  Potential.all fun c => Potential.all fun d => Potential.units (sizeMono l c d le)

theorem growJoins (v : Pair.Trace B) (le : i ≤ j) :
    Tracks (joins v i) (joins v j) (∀ c s, ((v.channel c).cut i).joined s =
      ((v.channel c).cut j).joined s) :=
  Potential.all fun c => Potential.all fun s => Potential.flag (((v.channel c).grows le).joined s)

theorem four (v : Pair.Trace B) (i) : joins v i ≤ 4 := by
  have bit (a : Bool) : Potential.bit a ≤ 1 := by cases a <;> decide
  have limit (c : D) : total (fun s => Potential.bit (((v.channel c).cut i).joined s)) ≤ 2 := by
    rw [Potential.twoEntries]
    exact Nat.add_le_add (bit _) (bit _)
  rw [joins,Potential.twoEntries]
  exact Nat.add_le_add (limit _) (limit _)

theorem increases {c} (l : Lines v) (hit : Lift.Visible (v.channel c) i) :
    volume l i < volume l (i+1) := by
  obtain ⟨d,s,b,yes⟩ := hit
  obtain ⟨k,pos⟩ := location l yes
  have track := growFrames l (Nat.le_succ i)
  exact Nat.lt_of_le_of_ne track.le fun eq =>
    Nat.ne_of_lt (Nat.lt_of_le_of_lt pos.lower pos.upper) (track.equal eq c d)

theorem localRise {c} (h : Lift.LocalJoin (v.channel c) i) : joins v i < joins v (i+1) := by
  obtain ⟨s,_,_,_,_,off,on⟩ := h.token
  have track := growJoins v (Nat.le_succ i)
  exact Nat.lt_of_le_of_ne track.le fun eq =>
    Bool.false_ne_true (off.symm.trans ((track.equal eq c s).trans on))

theorem boundChanges (v : Pair.Trace B) (f : Nat → Nat)
    (mono : ∀ i, f i ≤ f (i+1)) (up : ∀ c i, Effective v c i → f i < f (i+1)) (t n) :
    f t + (changes v t n).length ≤ f (t+n) := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    have next : changes v t (n+1) = changes v t n ++ ([t+n].filter (useful v)) := by
      rw [changes,List.range_succ,List.map_append,List.filter_append]; rfl
    rw [next,List.length_append,show t+n.succ = t+n+1 by omega]
    by_cases increase : weight B (v.state (t+n)) < weight B (v.state (t+n+1))
    · obtain ⟨c,step⟩ := (Potential.strict v _).mp increase
      have more := up c _ step
      simp only [List.filter_cons,useful,decide_eq_true increase,ite_true,List.filter_nil,
        List.length_cons,List.length_nil]
      omega
    · have more := mono (t+n)
      simp only [List.filter_cons,useful,decide_eq_false increase,Bool.false_eq_true,ite_false,
        List.filter_nil,List.length_nil]
      omega

theorem silentBound (l : Lines v) (t n) :
    volume l t + (changes v t n).length ≤ volume l (t+n) + (4 - joins v t) := by
  have out := boundChanges v (fun i => volume l i + joins v i)
    (fun i => Nat.add_le_add (growFrames l (Nat.le_succ i)).le (growJoins v (Nat.le_succ i)).le)
    (by
      intro c i step
      rcases Lift.activity step.strict with h|h
      · exact Nat.add_lt_add_of_lt_of_le (increases l h) (growJoins v (Nat.le_succ i)).le
      · exact Nat.add_lt_add_of_le_of_lt (growFrames l (Nat.le_succ i)).le (localRise h)) t n
  have late := four v (t+n)
  omega

theorem frameBound (all : RoutedAll B) (l : Lines v) (t n) :
    volume l t + (changes v t n).length ≤ volume l (t+n) :=
  boundChanges v (volume l) (fun i => (growFrames l (Nat.le_succ i)).le)
    (fun c i step => increases l ((Lift.activity step.strict).resolve_right (noSilent all v c i))) t n

#assert_proof_axioms growFrames
#assert_proof_axioms growJoins
#assert_proof_axioms four
#assert_proof_axioms increases
#assert_proof_axioms localRise
#assert_proof_axioms boundChanges
#assert_proof_axioms silentBound
#assert_proof_axioms frameBound
end Q1.Progress.Native.Joint.Mapping
