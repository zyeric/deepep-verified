import O1Core

namespace Q1.Progress.Output

def Snapshot.read (x : Snapshot) (B : Launch) (d : D) (r : R) (p : Point) :=
  ((x.entries d r)[p.index]?).map (Mark.entry B d p)

def Snapshot.ready (x : Snapshot) (a : Input) := decide (Complete a (x.state.cut a))

variable {B : Launch} {v : Pair.Trace B}
def observe (v : Pair.Trace B) (c : D) (d : D) (r : R) (n : Nat) :=
  sample (B.slice c) d r (v.channel c).offer n

theorem observedRead (cold : v.state 0 = Pair.initial B) (d r n) (p : Point) (e : Item) :
    (observe v p.channel d r n).read B d r p = some e ↔
      Actual v d r n e ∧ e.point = p := by
  rw [Snapshot.read,observe,sample_ledger (congrFun cold _)]
  exact recover_iff cold

theorem observedComplete (cold : v.state 0 = Pair.initial B) (d r n) :
    (∀ c, (observe v c d r n).ready (B.slice c) = true) ↔ Done v n := by
  have h (c : D) := sample_eq (u := v.channel c) (congrFun cold c) d r n
  simp only [Snapshot.ready,observe,h,decide_eq_true_eq,Done,Run.cut]

theorem exactSample (cold : v.state 0 = Pair.initial B) (d r n)
    (ok : ∀ c, (observe v c d r n).ready (B.slice c) = true) :
    ∀ d' r', Result v d' r' n := result cold ((observedComplete cold d r n).mp ok)

#assert_proof_axioms observedRead
#assert_proof_axioms observedComplete
#assert_proof_axioms exactSample
end Q1.Progress.Output
