import ProgressAudit
namespace Q1.Progress.Routed

def recorded : Launch where
  length _ := 128
  cut _ := 64
  mask s d t :=
    let columns : Array (Array (Fin 256)) := #[#[128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1],
    #[0,0,0,130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,144,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,1,0,0,130,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,144,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0],
    #[1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128,1,128],
    #[0,16,0,0,0,0,0,0,0,0,0,132,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,160,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,129,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,132,0,0,0,192,0,0,128,0,0,0,0,0,0,16,0,0,160,0,0,0,0,0,0,4,0,0,8,0,0,0,0,0,0,129,0,0,0,0,0,0,32,0,0,64,0,0,0,0,0,0,136,0]]
    (((columns[2*s.val + d.val]?).getD #[])[t]?).getD 0

def bySource (c d s : D) : Nat :=
  let totals := [[64, 5, 64, 7], [64, 8, 64, 13]]
  ((totals[c.val]?.getD [])[2*s.val + d.val]?).getD 0

def byReader (c d : D) (r : R) : Nat :=
  let counts := [[64, 0, 0, 0, 0, 0, 0, 64, 1, 1, 2, 2, 2, 2, 1, 6], [64, 0, 0, 0, 0, 0, 0, 64, 2, 2, 3, 3, 3, 3, 3, 9]]
  ((counts[c.val]?.getD [])[8*d.val + r.val]?).getD 0

theorem sourceSplit : recorded.source = recorded := by
  have same (a : Launch) (cut : ∀ s, (a.length s + 1) / 2 = a.cut s)
      (lag : a.nvlLag = 0) : a.source = a := by
    simp only [Launch.source,cut,← lag]
  exact same recorded (by decide +revert +kernel) (by decide +kernel)

theorem demands (c d s : D) :
    (recorded.slice c).total d s = bySource c d s ∧ 4 < (recorded.slice c).total d s :=
  by decide +revert +kernel

theorem counts (c d : D) (r : R) :
    (recorded.slice c).rows d r = byReader c d r := by
  rw [Input.rows_eq]
  decide +revert +kernel

theorem launched : (Pair.client recorded).Fair ∧ ∃ n, (Pair.client recorded).Finished n :=
  Pair.runLaunch recorded

#assert_proof_axioms sourceSplit
#assert_proof_axioms launched
#assert_proof_axioms demands
#assert_proof_axioms counts
#check sourceSplit
#check launched
#check demands
#check counts
#print axioms launched
end Q1.Progress.Routed
